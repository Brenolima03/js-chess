// Chess server: serves the static files over HTTP AND handles WebSocket
// connections on the same port. One `npm start` runs everything.
// Clients validate their own moves; this server only brokers rooms and relays.

const http = require('http');
const fs = require('fs');
const path = require('path');
const { WebSocketServer } = require('ws');

const PORT = process.env.PORT || 8080;

// ---- Static file serving ----

const MIME = {
  '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css',
  '.json': 'application/json', '.ico': 'image/x-icon',
};

const server = http.createServer((req, res) => {
  // Map "/" to index.html; strip query string.
  let urlPath = decodeURIComponent(req.url.split('?')[0]);
  if (urlPath === '/') urlPath = '/index.html';

  const filePath = path.join(__dirname, urlPath);
  // Prevent path traversal outside the project folder.
  if (!filePath.startsWith(__dirname)) { res.writeHead(403); return res.end('Forbidden'); }

  fs.readFile(filePath, (err, data) => {
    if (err) { res.writeHead(404); return res.end('Not found'); }
    res.writeHead(200, { 'Content-Type': MIME[path.extname(filePath)] || 'application/octet-stream' });
    res.end(data);
  });
});

// ---- WebSocket relay on the same server ----

const wss = new WebSocketServer({ server });
const rooms = new Map(); // code -> { players: [ws, ...] }

const send = (ws, type, data = {}) => {
  if (ws && ws.readyState === ws.OPEN) ws.send(JSON.stringify({ type, ...data }));
};
const opp = c => c === 'white' ? 'black' : 'white';

function newCode() {
  let code;
  do { code = String(Math.floor(100000 + Math.random() * 900000)); }
  while (rooms.has(code));
  return code;
}

wss.on('connection', ws => {
  ws.room = null;

  ws.on('message', raw => {
    let msg;
    try { msg = JSON.parse(raw); } catch { return; }

    if (msg.type === 'create') {
      const code = newCode();
      // Creator may request a color ('white'|'black'|'random') and a time control.
      let color = msg.color || 'white';
      if (color === 'random') color = Math.random() < 0.5 ? 'white' : 'black';
      const time = typeof msg.time === 'number' ? msg.time : 0;
      rooms.set(code, { players: [ws], creatorColor: color, time });
      ws.room = code; ws.color = color;
      send(ws, 'created', { code, color, time });
      return;
    }

    if (msg.type === 'join') {
      const room = rooms.get(msg.code);
      if (!room) return send(ws, 'error', { reason: 'Room not found' });
      if (room.players.length >= 2) return send(ws, 'error', { reason: 'Room is full' });
      room.players.push(ws);
      ws.room = msg.code; ws.color = opp(room.creatorColor);
      send(ws, 'joined', { code: msg.code, color: ws.color, time: room.time });
      // Tell both players their color and the agreed time so they start in sync.
      room.players.forEach(p => send(p, 'start', { yourColor: p.color, time: room.time }));
      return;
    }

    if (msg.type === 'move' || msg.type === 'resign' || msg.type === 'rematch' || msg.type === 'restart') {
      const room = rooms.get(ws.room);
      if (!room) return;
      room.players.forEach(p => { if (p !== ws) send(p, msg.type, msg); });
      return;
    }
  });

  ws.on('close', () => {
    const room = rooms.get(ws.room);
    if (!room) return;
    room.players.forEach(p => { if (p !== ws) send(p, 'opponent-left'); });
    rooms.delete(ws.room);
  });
});

// ---- Start / error handling ----

server.on('error', err => {
  if (err.code === 'EADDRINUSE') {
    console.error(`\nPort ${PORT} is already in use — another server is probably still running.`);
    console.error(`Close it, or start on a different port:  set PORT=8081 && node server.js  (Windows)`);
    console.error(`                                          PORT=8081 node server.js         (macOS/Linux)\n`);
  } else {
    console.error('Server error:', err.message);
  }
  process.exit(1);
});

server.listen(PORT, () => {
  console.log(`Chess running at  http://localhost:${PORT}`);
  console.log(`Open that URL in two browser tabs (or share your LAN IP) to play.`);
});
