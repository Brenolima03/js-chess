const BOARD_SIZE = 8;
const FILE_LETTERS = ["A", "B", "C", "D", "E", "F", "G", "H"];
const PIECE_GLYPHS = {
  king: "♚", queen: "♛", rook: "♜", bishop: "♝", knight: "♞", pawn: "♟"
};
const PIECE_VALUES = {
  pawn: 100, knight: 320, bishop: 330, rook: 500, queen: 900, king: 20000
};
const BACK_RANK = [
  "rook", "knight", "bishop", "queen", "king", "bishop", "knight", "rook"
];
const CENTER_BONUS_PIECES = new Set(["pawn", "knight", "bishop"]);
const DIFFICULTY_NAMES = { 0: "Random", 1: "Easy", 2: "Medium", 3: "Hard" };
const TIME_OPTIONS = [
  ["1 min bullet", 60000],
  ["3 min blitz", 180000],
  ["5 min blitz", 300000],
  ["10 min rapid", 600000],
  ["Stopwatch (count up)", 0],
];
const DEFAULT_TIME = 300000;
const LOW_TIME_THRESHOLD = 20000;
const AI_MOVE_DELAY = 300;
const CLOCK_TICK = 200;
const DRAG_THRESHOLD = 6;


let board;
let currentTurn;
let selectedSquare;
let selectedMoves;
let gameIsOver;
let capturedPieces;
let enPassantTarget;
let lastMove;

let gameMode;
let humanColor;
let aiColor;
let aiDifficulty;
let boardIsFlipped;
let aiIsThinking;
let returnScreen;

let clock;
let clockInterval;
let clockHasStarted;
let timeControl;
let clockCountsUp;

let socket;
let onlineColor;
let applyingRemoteMove;
let currentRoomCode;

let pendingLocalColor = "white";
let pendingOnlineColor = "white";

const elementById = id => document.getElementById(id);
const opponentOf = color => color === "white" ? "black" : "white";
const capitalize = word => word[0].toUpperCase() + word.slice(1);
const isOnBoard = (row, col) =>
  row >= 0 && row < BOARD_SIZE && col >= 0 && col < BOARD_SIZE;
const copyBoard = source =>
  source.map(row => row.map(piece => piece ? { ...piece } : null));

function createStartingBoard() {
  const pieceAt = (row, col) => {
    if (row === 0) {
      return { type: BACK_RANK[col], color: "black", moved: false };
    }
    if (row === 1) return { type: "pawn", color: "black", moved: false };
    if (row === 6) return { type: "pawn", color: "white", moved: false };
    if (row === 7) {
      return { type: BACK_RANK[col], color: "white", moved: false };
    }
    return null;
  };
  return Array.from({ length: BOARD_SIZE }, (_, row) =>
    Array.from({ length: BOARD_SIZE }, (_, col) => pieceAt(row, col)));
}

function addPieceMoves(grid, row, col, piece, enPassant, moves) {
  const color = piece.color, enemy = opponentOf(color);
  const push = (tr, tc, extra) =>
    moves.push({ from: [row, col], to: [tr, tc], ...extra });

  const slide = dirs => {
    for (const [dr, dc] of dirs) {
      let r = row + dr, c = col + dc;
      while (isOnBoard(r, c)) {
        const t = grid[r][c];
        if (!t) push(r, c);
        else { if (t.color !== color) push(r, c); break; }
        r += dr; c += dc;
      }
    }
  };
  const step = offs => {
    for (const [dr, dc] of offs) {
      const r = row + dr, c = col + dc;
      if (isOnBoard(r, c) && (!grid[r][c] || grid[r][c].color !== color)) {
        push(r, c);
      }
    }
  };
  const ROOK = [[-1, 0], [1, 0], [0, -1], [0, 1]];
  const BISHOP = [[-1, -1], [-1, 1], [1, -1], [1, 1]];
  switch (piece.type) {
    case "rook": return slide(ROOK);
    case "bishop": return slide(BISHOP);
    case "queen": return slide([...ROOK, ...BISHOP]);
    case "knight": return step([
      [-2, -1], [-2, 1], [-1, -2], [-1, 2], [1, -2], [1, 2], [2, -1], [2, 1]
    ]);
    case "king": {
      step([...ROOK, ...BISHOP]);
      if (piece.moved) return;
      const kRook = grid[row][7], qRook = grid[row][0];
      if (
        kRook && kRook.type === "rook" && !kRook.moved &&
        !grid[row][5] && !grid[row][6]
      ) {
        push(row, 6, { flag: "castle", rook: [row, 7], rookTo: [row, 5] });
      }
      if (
        qRook && qRook.type === "rook" && !qRook.moved &&
        !grid[row][1] && !grid[row][2] && !grid[row][3]
      ) {
        push(row, 2, { flag: "castle", rook: [row, 0], rookTo: [row, 3] });
      }
      return;
    }
    case "pawn": {
      const forward = color === "white" ? -1 : 1;
      const startRow = color === "white" ? 6 : 1;
      const promoteRow = color === "white" ? 0 : 7;
      const ahead = row + forward;
      if (isOnBoard(ahead, col) && !grid[ahead][col]) {
        push(ahead, col, { flag: ahead === promoteRow ? "promo" : undefined });
        if (row === startRow && !grid[row + forward * 2][col]) {
          push(row + forward * 2, col);
        }
      }
      for (const dc of [-1, 1]) {
        const r = row + forward, c = col + dc;
        if (!isOnBoard(r, c)) continue;
        if (grid[r][c] && grid[r][c].color === enemy) {
          push(r, c, { flag: r === promoteRow ? "promo" : undefined });
        }
        else if (enPassant && enPassant[0] === r && enPassant[1] === c) {
          push(r, c, { flag: "enpassant", capturedAt: [row, c] });
        }
      }
      return;
    }
  }
}

function pseudoLegalMoves(grid, color, enPassant) {
  const moves = [];
  for (let row = 0; row < BOARD_SIZE; row++) {
    for (let col = 0; col < BOARD_SIZE; col++) {
      const piece = grid[row][col];
      if (piece && piece.color === color) {
        addPieceMoves(grid, row, col, piece, enPassant, moves);
      }
    }
  }
  return moves;
}

function findKing(grid, color) {
  for (let row = 0; row < BOARD_SIZE; row++) {
    for (let col = 0; col < BOARD_SIZE; col++) {
      const piece = grid[row][col];
      if (piece && piece.type === "king" && piece.color === color) {
        return [row, col];
      }
    }
  }
  return null;
}

function squareIsAttacked(grid, row, col, byColor) {
  return pseudoLegalMoves(grid, byColor, null).some(move =>
    move.to[0] === row && move.to[1] === col && move.flag !== "castle"
  );
}

function isInCheck(grid, color) {
  const king = findKing(grid, color);
  return king
    ? squareIsAttacked(grid, king[0], king[1], opponentOf(color))
    : false;
}

function makeMoveOnBoard(grid, move, promoteTo = "queen") {
  const [fromRow, fromCol] = move.from;
  const [toRow, toCol] = move.to;
  const piece = grid[fromRow][fromCol];
  const captureSquare = move.flag === "enpassant" ? move.capturedAt : move.to;
  const captured = grid[captureSquare[0]][captureSquare[1]];
  grid[captureSquare[0]][captureSquare[1]] = null;
  grid[toRow][toCol] = { ...piece, moved: true };
  grid[fromRow][fromCol] = null;
  if (move.flag === "promo") grid[toRow][toCol].type = promoteTo;
  if (move.flag === "castle") {
    const rook = grid[move.rook[0]][move.rook[1]];
    grid[move.rookTo[0]][move.rookTo[1]] = { ...rook, moved: true };
    grid[move.rook[0]][move.rook[1]] = null;
  }
  return captured;
}

function castlingPathIsSafe(grid, move, color) {
  if (isInCheck(grid, color)) return false;
  const passedCols = move.to[1] === 6 ? [5, 6] : [3, 2];
  return !passedCols.some(col =>
    squareIsAttacked(grid, move.from[0], col, opponentOf(color))
  );
}

function legalMoves(grid, color, enPassant) {
  const result = [];
  for (const move of pseudoLegalMoves(grid, color, enPassant)) {
    if (move.flag === "castle" && !castlingPathIsSafe(grid, move, color)) {
      continue;
    }
    const trial = copyBoard(grid);
    makeMoveOnBoard(trial, move);
    if (!isInCheck(trial, color)) result.push(move);
  }
  return result;
}

function enPassantTargetAfter(grid, move) {
  const piece = grid[move.from[0]][move.from[1]];
  const isDoubleStep = piece && piece.type === "pawn" &&
    Math.abs(move.to[0] - move.from[0]) === 2;
  return isDoubleStep ? [(move.to[0] + move.from[0]) / 2, move.to[1]] : null;
}

function nonKingMaterial(grid, color) {
  let total = 0;
  for (let row = 0; row < BOARD_SIZE; row++) {
    for (let col = 0; col < BOARD_SIZE; col++) {
      const piece = grid[row][col];
      if (piece && piece.color === color && piece.type !== "king") {
        total += PIECE_VALUES[piece.type];
      }
    }
  }
  return total;
}

function matingBonus(grid, attacker) {
  const defender = opponentOf(attacker);
  if (nonKingMaterial(grid, defender) > 0) return 0;
  if (nonKingMaterial(grid, attacker) < PIECE_VALUES.rook) return 0;
  const attackerKing = findKing(grid, attacker);
  const defenderKing = findKing(grid, defender);
  if (!attackerKing || !defenderKing) return 0;
  const fromCenter =
    Math.abs(3.5 - defenderKing[0]) + Math.abs(3.5 - defenderKing[1]);
  const kingsApart = Math.max(
    Math.abs(attackerKing[0] - defenderKing[0]),
    Math.abs(attackerKing[1] - defenderKing[1])
  );
  return fromCenter * 12 + (14 - kingsApart) * 6;
}

function evaluateBoard(grid, color) {
  let score = 0;
  for (let row = 0; row < BOARD_SIZE; row++) {
    for (let col = 0; col < BOARD_SIZE; col++) {
      const piece = grid[row][col];
      if (!piece) continue;
      let value = PIECE_VALUES[piece.type];
      if (CENTER_BONUS_PIECES.has(piece.type)) {
        value +=
          ((3.5 - Math.abs(3.5 - row)) + (3.5 - Math.abs(3.5 - col))) * 4;
      }
      score += piece.color === color ? value : -value;
    }
  }
  score += matingBonus(grid, color);
  score -= matingBonus(grid, opponentOf(color));
  return score;
}

function negamax(grid, color, depth, alpha, beta, enPassant) {
  if (depth === 0) return evaluateBoard(grid, color);
  const moves = legalMoves(grid, color, enPassant);
  if (!moves.length) return isInCheck(grid, color) ? -100000 - depth : 0;
  let best = -Infinity;
  for (const move of moves) {
    const trial = copyBoard(grid);
    const nextEnPassant = enPassantTargetAfter(grid, move);
    makeMoveOnBoard(trial, move);
    const score = -negamax(
      trial, opponentOf(color), depth - 1, -beta, -alpha, nextEnPassant
    );
    if (score > best) best = score;
    if (best > alpha) alpha = best;
    if (alpha >= beta) break;
  }
  return best;
}

function chooseAiMove(moves) {
  if (aiDifficulty === 0) {
    return moves[Math.floor(Math.random() * moves.length)];
  }
  let best = -Infinity;
  let bestMoves = [];
  for (const move of moves) {
    const trial = copyBoard(board);
    const nextEnPassant = enPassantTargetAfter(board, move);
    makeMoveOnBoard(trial, move);
    const score = -negamax(
      trial, opponentOf(aiColor), aiDifficulty - 1,
      -Infinity, Infinity, nextEnPassant
    );
    if (score > best) { best = score; bestMoves = [move]; }
    else if (score === best) bestMoves.push(move);
  }
  return bestMoves[Math.floor(Math.random() * bestMoves.length)];
}

function formatTime(ms) {
  const totalSeconds = Math.max(0, Math.floor(ms / 1000));
  const minutes = Math.floor(totalSeconds / 60);
  const seconds = String(totalSeconds % 60).padStart(2, "0");
  return `${minutes}:${seconds}`;
}

function paintClock(position, color) {
  elementById("name" + position).textContent = capitalize(color);
  elementById("time" + position).textContent = formatTime(clock[color]);
  const box = elementById("clock" + position);
  box.classList.toggle(
    "active", clockHasStarted && !gameIsOver && currentTurn === color
  );
  box.classList.toggle(
    "low", !clockCountsUp && clock[color] <= LOW_TIME_THRESHOLD
  );
}

function paintClocks() {
  const bottomColor = boardIsFlipped ? "black" : "white";
  paintClock("Bottom", bottomColor);
  paintClock("Top", opponentOf(bottomColor));
}

function stopClockCountdown() {
  clearInterval(clockInterval);
  clockInterval = null;
}

function showCurrentStatus() {
  if (gameIsOver) return;
  const text = isInCheck(board, currentTurn)
    ? `${capitalize(currentTurn)} is in check`
    : `${capitalize(currentTurn)} to move`;
  const background = currentTurn === "white" ? "#fff" : "#1a1a1a";
  const dot = `<span class="turn-dot" style="background:${background}"></span>`;
  elementById("status").innerHTML = dot + text;
}

function showGameOver(title, detail, winner) {
  gameIsOver = true;
  aiIsThinking = false;
  stopClockCountdown();
  paintClocks();
  elementById("overTitle").textContent = title;
  elementById("overDetail").textContent = detail;
  const icon = elementById("overIcon");
  icon.textContent = winner ? PIECE_GLYPHS.king : "½";
  icon.className = "over-icon " + (winner || "draw");
  elementById("over").classList.remove("hidden");
}

function startClockCountdown() {
  stopClockCountdown();
  let previous = Date.now();
  clockInterval = setInterval(() => {
    const elapsed = Date.now() - previous;
    previous = Date.now();
    if (clockCountsUp) clock[currentTurn] += elapsed;
    else {
      clock[currentTurn] -= elapsed;
      if (clock[currentTurn] <= 0) {
        clock[currentTurn] = 0;
        const winner = opponentOf(currentTurn);
        showGameOver(
          `${capitalize(winner)} won`,
          `${capitalize(currentTurn)} ran out of time`,
          winner
        );
      }
    }
    paintClocks();
  }, CLOCK_TICK);
}

function boardRowToScreenRow(row) {
  return boardIsFlipped ? BOARD_SIZE - 1 - row : row;
}

function paintCaptured() {
  const rowHtml = (pieces, glyphClass, shadow, label) =>
    `<span class="cap-lbl">${label}</span>` + pieces
      .map(piece =>
        `<span class="piece ${glyphClass}" style="text-shadow:${shadow}">` +
        `${PIECE_GLYPHS[piece.type]}</span>`
      )
      .join("");
  elementById("capW").innerHTML =
    rowHtml(capturedPieces.white, "black", "none", "White captured");
  elementById("capB").innerHTML =
    rowHtml(capturedPieces.black, "white", "0 0 1px #000", "Black captured");
}

function renderBoard() {
  const boardElement = elementById("board");
  boardElement.innerHTML = "";
  const fragment = document.createDocumentFragment();
  const checkedKing = (!gameIsOver && isInCheck(board, currentTurn))
    ? findKing(board, currentTurn)
    : null;
  const blank = () => fragment.appendChild(document.createElement("div"));
  const label = text => {
    const labelElement = document.createElement("div");
    labelElement.className = "lbl";
    labelElement.textContent = text;
    fragment.appendChild(labelElement);
  };
  const cell = (row, col) => {
    const el = document.createElement("div");
    el.className = "cell " + ((row + col) % 2 === 0 ? "light" : "dark");
    el.dataset.r = row;
    el.dataset.c = col;
    if (
      selectedSquare && selectedSquare[0] === row && selectedSquare[1] === col
    ) {
      el.classList.add("selected");
    }
    if (checkedKing && checkedKing[0] === row && checkedKing[1] === col) {
      el.classList.add("check");
    }
    const isDest = lastMove && lastMove.to[0] === row && lastMove.to[1] === col;
    if (isDest) el.classList.add("just-moved");
    const move = selectedMoves.find(m => m.to[0] === row && m.to[1] === col);
    if (move) {
      const dot = document.createElement("div");
      const isCapture = board[row][col] || move.flag === "enpassant";
      dot.className = "dot" + (isCapture ? " cap" : "");
      el.appendChild(dot);
    }
    const piece = board[row][col];
    if (piece) {
      const glyph = document.createElement("span");
      glyph.className = `piece ${piece.color}` + (isDest ? " moved-in" : "");
      glyph.textContent = PIECE_GLYPHS[piece.type];
      el.appendChild(glyph);
    }
    fragment.appendChild(el);
  };
  blank();
  for (let i = 0; i < BOARD_SIZE; i++) blank();
  blank();
  for (let vr = 0; vr < BOARD_SIZE; vr++) {
    const row = boardRowToScreenRow(vr);
    label(BOARD_SIZE - row);
    for (let vc = 0; vc < BOARD_SIZE; vc++) cell(row, boardRowToScreenRow(vc));
    blank();
  }
  blank();
  for (let vc = 0; vc < BOARD_SIZE; vc++) {
    label(FILE_LETTERS[boardRowToScreenRow(vc)]);
  }
  blank();
  boardElement.appendChild(fragment);
  paintCaptured();
}

function sendToOpponent(type, data) {
  if (socket && socket.readyState === WebSocket.OPEN) {
    socket.send(JSON.stringify({ type, ...data }));
  }
}

function scheduleAiMove() {
  if (gameMode !== "cpu" || currentTurn !== aiColor || gameIsOver) return;
  aiIsThinking = true;
  elementById("thinking").textContent = "Thinking…";
  setTimeout(runAiMove, AI_MOVE_DELAY);
}

function isInsufficientMaterial(grid) {
  const nonKings = [];
  for (let row = 0; row < BOARD_SIZE; row++) {
    for (let col = 0; col < BOARD_SIZE; col++) {
      const piece = grid[row][col];
      if (piece && piece.type !== "king") nonKings.push({ ...piece, row, col });
    }
  }
  if (nonKings.length === 0) return true;
  if (nonKings.length === 1) {
    return nonKings[0].type === "bishop" || nonKings[0].type === "knight";
  }
  if (nonKings.length === 2 && nonKings.every(p => p.type === "bishop")) {
    const squareColor = p => (p.row + p.col) % 2;
    return squareColor(nonKings[0]) === squareColor(nonKings[1]);
  }
  return false;
}

function checkForGameEnd() {
  if (isInsufficientMaterial(board)) {
    showGameOver("Draw", "Insufficient material", null);
    return true;
  }
  if (legalMoves(board, currentTurn, enPassantTarget).length > 0) {
    showCurrentStatus();
    return false;
  }
  if (isInCheck(board, currentTurn)) {
    const winner = opponentOf(currentTurn);
    showGameOver(`${capitalize(winner)} won`, "Checkmate", winner);
  } else {
    showGameOver("Draw", "Stalemate", null);
  }
  return true;
}

function playMove(move) {
  if (gameMode === "online" && !applyingRemoteMove) {
    sendToOpponent("move", {
      move: { from: move.from, to: move.to, flag: move.flag }
    });
  }
  const captured = makeMoveOnBoard(board, move);
  if (captured) capturedPieces[currentTurn].push(captured);
  enPassantTarget = enPassantTargetAfter(board, move);
  lastMove = { from: move.from, to: move.to };
  selectedSquare = null;
  selectedMoves = [];
  currentTurn = opponentOf(currentTurn);
  if (!clockHasStarted) { clockHasStarted = true; startClockCountdown(); }
  renderBoard();
  paintClocks();
  if (checkForGameEnd()) { stopClockCountdown(); return; }
  scheduleAiMove();
}

function runAiMove() {
  if (gameIsOver) { aiIsThinking = false; return; }
  const moves = legalMoves(board, aiColor, enPassantTarget);
  if (!moves.length) { aiIsThinking = false; return; }
  const move = chooseAiMove(moves);
  aiIsThinking = false;
  elementById("thinking").textContent = "";
  playMove(move);
}

function applyRemoteMove(data) {
  const move = legalMoves(board, currentTurn, enPassantTarget).find(m =>
    m.from[0] === data.from[0] && m.from[1] === data.from[1] &&
    m.to[0] === data.to[0] && m.to[1] === data.to[1] && m.flag === data.flag);
  if (!move) return;
  applyingRemoteMove = true;
  playMove(move);
  applyingRemoteMove = false;
}

function selectSquare(row, col) {
  selectedSquare = [row, col];
  lastMove = null;
  selectedMoves = legalMoves(board, currentTurn, enPassantTarget)
    .filter(m => m.from[0] === row && m.from[1] === col);
  renderBoard();
}

function clearSelection() {
  selectedSquare = null;
  selectedMoves = [];
  renderBoard();
}

function pieceBelongsToTurn(row, col) {
  return board[row][col] && board[row][col].color === currentTurn;
}

function playerCanAct() {
  if (gameIsOver || aiIsThinking) return false;
  if (gameMode === "cpu") return currentTurn === humanColor;
  if (gameMode === "online") return currentTurn === onlineColor;
  return true;
}

function tryMoveSelectedTo(row, col) {
  const move = selectedMoves.find(m => m.to[0] === row && m.to[1] === col);
  if (move) playMove(move);
  return Boolean(move);
}

function handleSquareTap(row, col) {
  if (!playerCanAct()) return;
  if (selectedSquare) {
    if (selectedSquare[0] === row && selectedSquare[1] === col) {
      return clearSelection();
    }
    if (tryMoveSelectedTo(row, col)) return;
    if (pieceBelongsToTurn(row, col)) return selectSquare(row, col);
    return clearSelection();
  }
  if (pieceBelongsToTurn(row, col)) selectSquare(row, col);
}

function newGame() {
  board = createStartingBoard();
  currentTurn = "white";
  selectedSquare = null;
  selectedMoves = [];
  gameIsOver = false;
  aiIsThinking = false;
  capturedPieces = { white: [], black: [] };
  enPassantTarget = null;
  lastMove = null;
  clockCountsUp = timeControl === 0;
  clock = clockCountsUp
    ? { white: 0, black: 0 }
    : { white: timeControl, black: timeControl };
  clockHasStarted = false;
  stopClockCountdown();
  elementById("over").classList.add("hidden");
  elementById("thinking").textContent = "";
  renderBoard();
  paintClocks();
  showCurrentStatus();
  if (gameMode === "cpu" && aiColor === "white") scheduleAiMove();
}

function restartGame() {
  if (gameMode === "online") sendToOpponent("restart", {});
  newGame();
}

const floatingDragPiece = () => elementById("dragFollower");

function clearDropTargetHighlights() {
  document.querySelectorAll(".cell.hover")
    .forEach(cell => cell.classList.remove("hover"));
}

function cellAtScreenPoint(x, y) {
  const cell = document.elementFromPoint(x, y)?.closest(".cell");
  if (!cell || cell.dataset.r === undefined) return null;
  return { row: +cell.dataset.r, col: +cell.dataset.c, element: cell };
}

let dragState = null;

function onPointerMove(event) {
  if (!dragState) return;
  const movedFar =
    Math.hypot(event.clientX - dragState.x, event.clientY - dragState.y)
    >= DRAG_THRESHOLD;
  if (!dragState.moved && !movedFar) return;
  dragState.moved = true;
  if (!dragState.dragging) {
    if (!pieceBelongsToTurn(dragState.row, dragState.col)) return;
    dragState.dragging = true;
    selectSquare(dragState.row, dragState.col);
    const piece = board[dragState.row][dragState.col];
    const follower = floatingDragPiece();
    follower.textContent = PIECE_GLYPHS[piece.type];
    follower.className = `piece ${piece.color}`;
    follower.style.fontSize =
      getComputedStyle(elementById("board")).getPropertyValue("--cell");
    follower.style.display = "block";
    const selector =
      `.cell[data-r="${dragState.row}"][data-c="${dragState.col}"] .piece`;
    document.querySelector(selector)?.classList.add("dragging");
  }
  Object.assign(floatingDragPiece().style, {
    left: event.clientX + "px",
    top: event.clientY + "px"
  });
  clearDropTargetHighlights();
  const over = cellAtScreenPoint(event.clientX, event.clientY);
  const overIsTarget = over && selectedMoves.some(m =>
    m.to[0] === over.row && m.to[1] === over.col
  );
  if (overIsTarget) {
    over.element.classList.add("hover");
  }
}

function onPointerUp(event) {
  window.removeEventListener("pointermove", onPointerMove);
  window.removeEventListener("pointerup", onPointerUp);
  floatingDragPiece().style.display = "none";
  clearDropTargetHighlights();
  const finished = dragState;
  dragState = null;
  if (!finished) return;
  if (!finished.moved || !finished.dragging) {
    return handleSquareTap(finished.row, finished.col);
  }
  const drop = cellAtScreenPoint(event.clientX, event.clientY);
  if (!drop || !tryMoveSelectedTo(drop.row, drop.col)) clearSelection();
}

function onPointerDown(event) {
  if (!playerCanAct()) return;
  const cell = cellAtScreenPoint(event.clientX, event.clientY);
  if (!cell) return;
  event.preventDefault();
  dragState = {
    row: cell.row, col: cell.col,
    x: event.clientX, y: event.clientY,
    moved: false, dragging: false
  };
  window.addEventListener("pointermove", onPointerMove);
  window.addEventListener("pointerup", onPointerUp);
}

function showMenuScreen(name) {
  document.querySelectorAll(".screen").forEach(screen =>
    screen.classList.toggle("hidden", screen.dataset.screen !== name));
}

function showGameScreen(badgeText, backText, canRestart) {
  elementById("badge").textContent = badgeText;
  elementById("gameBack").textContent = backText;
  elementById("restart").classList.toggle("hidden", !canRestart);
  elementById("menu").classList.add("hidden");
  elementById("game").classList.remove("hidden");
  newGame();
}

function beginLocalGame(mode, color, screen) {
  gameMode = mode;
  humanColor = color;
  aiColor = mode === "cpu" ? opponentOf(color) : null;
  boardIsFlipped = mode === "cpu" && color === "black";
  returnScreen = screen;
  const badge = mode === "cpu" ? DIFFICULTY_NAMES[aiDifficulty] : "Local";
  showGameScreen(badge, "← Back", true);
}

function startOnlineGame(color, time) {
  gameMode = "online";
  onlineColor = color;
  humanColor = color;
  aiColor = null;
  boardIsFlipped = color === "black";
  returnScreen = "online";
  timeControl = Number.isFinite(time) ? time : DEFAULT_TIME;
  showGameScreen("Online", "← Leave game", false);
}

function exitToMenu(targetScreen) {
  stopClockCountdown();
  if (socket) { socket.close(); socket = null; }
  gameMode = null;
  elementById("over").classList.add("hidden");
  elementById("game").classList.add("hidden");
  elementById("menu").classList.remove("hidden");
  showMenuScreen(targetScreen);
}

function returnToOnlineWithNotice(title, detail) {
  exitToMenu("online");
  elementById("noticeTitle").textContent = title;
  elementById("noticeDetail").textContent = detail;
  elementById("notice").classList.remove("hidden");
}

function handleServerMessage(message) {
  switch (message.type) {
    case "created":
      currentRoomCode = message.code;
      elementById("roomCode").textContent = message.code;
      break;
    case "start": startOnlineGame(message.yourColor, message.time); break;
    case "move": applyRemoteMove(message.move); break;
    case "restart": newGame(); break;
    case "opponent-left":
      if (gameMode === "online") {
        returnToOnlineWithNotice(
          "Opponent left", "Your opponent disconnected."
        );
      }
      break;
    case "error":
      elementById("joinErr").textContent =
        message.reason || "Something went wrong.";
      break;
  }
}

function connectToServer(onReady) {
  if (socket && socket.readyState === WebSocket.OPEN) {
    onReady();
    return;
  }
  const port = new URLSearchParams(location.search).get("port") || "8080";
  const protocol = location.protocol === "https:" ? "wss://" : "ws://";
  const url = location.host
    ? protocol + location.host
    : "ws://localhost:" + port;
  socket = new WebSocket(url);
  socket.onopen = onReady;
  socket.onmessage = event => {
    let message;
    try { message = JSON.parse(event.data); } catch { return; }
    handleServerMessage(message);
  };
  socket.onerror = () => {
    elementById("joinErr").textContent = "Could not reach the server.";
    elementById("createWait").textContent =
      "Server unreachable. Is it running?";
  };
}

function createSession() {
  const color = pendingOnlineColor;
  const rawTime = Number(elementById("time-online").value);
  const time = Number.isFinite(rawTime) ? rawTime : DEFAULT_TIME;
  showMenuScreen("create");
  elementById("roomCode").textContent = "------";
  elementById("createWait").textContent = "Waiting for opponent to join…";
  connectToServer(() => sendToOpponent("create", { color, time }));
}

function joinSession() {
  const code = elementById("joinCode").value.trim();
  elementById("joinErr").textContent = "";
  if (!/^\d{6}$/.test(code)) {
    elementById("joinErr").textContent = "Enter the 6-digit code.";
    return;
  }
  connectToServer(() => sendToOpponent("join", { code }));
}

function flashButtonLabel(button, text, revertText) {
  button.textContent = text;
  setTimeout(() => { button.textContent = revertText; }, 1500);
}

function copyRoomCode() {
  if (!currentRoomCode) return;
  const button = elementById("copyCode");
  const succeed = () => flashButtonLabel(button, "✓ Copied", "Copy code");
  const failMsg = () => flashButtonLabel(button, "Copy failed", "Copy code");
  if (navigator.clipboard?.writeText) {
    navigator.clipboard.writeText(currentRoomCode).then(succeed, failMsg);
    return;
  }
  const field = document.createElement("textarea");
  field.value = currentRoomCode;
  document.body.appendChild(field);
  field.select();
  try { document.execCommand("copy"); succeed(); } catch { failMsg(); }
  document.body.removeChild(field);
}

function shareRoomCode() {
  if (!currentRoomCode) return;
  const link = `${location.origin}${location.pathname}`;
  const text =
    `Play chess with me! Open ${link} , choose Online → ` +
    `Join session, and enter code ${currentRoomCode}`;
  window.open(`https://wa.me/?text=${encodeURIComponent(text)}`, "_blank");
}

function populateTimeDropdown(elementId) {
  elementById(elementId).innerHTML = TIME_OPTIONS
    .map(([label, ms]) => {
      const selected = ms === DEFAULT_TIME ? "selected" : "";
      return `<option value="${ms}" ${selected}>${label}</option>`;
    })
    .join("");
}

function highlightSelectedChoice(containerId, chosenButton) {
  document.querySelectorAll(`#${containerId} .choice`)
    .forEach(button =>
      button.classList.toggle("selected", button === chosenButton)
    );
}

function handleMenuClick(event) {
  const target = event.target;
  const action = target.dataset.go;
  const localColor = target.dataset.color;
  const remoteColor = target.dataset.ocolor;
  if (localColor) {
    pendingLocalColor = localColor;
    return highlightSelectedChoice("colorChoices", target);
  }
  if (remoteColor) {
    pendingOnlineColor = remoteColor;
    return highlightSelectedChoice("onlineColor", target);
  }
  if (!action) return;
  const menuScreens =
    ["home", "local", "cpu", "pvp", "online", "create-form", "join-form"];
  if (menuScreens.includes(action)) {
    if (action === "join-form") {
      elementById("joinErr").textContent = "";
      elementById("joinCode").value = "";
    }
    return showMenuScreen(action);
  }
  if (action === "create") return createSession();
  if (action === "do-join") return joinSession();
  if (action === "play-cpu") {
    aiDifficulty = Number(elementById("difficulty").value);
    timeControl = Number(elementById("time-cpu").value);
    const randomColor = Math.random() < 0.5 ? "white" : "black";
    const chosen =
      pendingLocalColor === "random" ? randomColor : pendingLocalColor;
    return beginLocalGame("cpu", chosen, "cpu");
  }
  if (action === "play-pvp") {
    timeControl = Number(elementById("time-pvp").value);
    return beginLocalGame("pvp", "both", "pvp");
  }
}

function attachEventListeners() {
  elementById("menu").addEventListener("click", handleMenuClick);
  elementById("board").addEventListener("pointerdown", onPointerDown);
  elementById("gameBack").addEventListener("click", () =>
    exitToMenu(returnScreen)
  );
  elementById("gameMenu").addEventListener("click", () => exitToMenu("home"));
  elementById("restart").addEventListener("click", restartGame);
  elementById("copyCode").addEventListener("click", copyRoomCode);
  elementById("shareCode").addEventListener("click", shareRoomCode);
  elementById("noticeOk").addEventListener("click", () =>
    elementById("notice").classList.add("hidden")
  );
  elementById("again").addEventListener("click", () => {
    elementById("over").classList.add("hidden");
    newGame();
  });
  elementById("overBack").addEventListener("click", () =>
    exitToMenu(returnScreen)
  );
}

function initializeApp() {
  const dragFollowerElement = document.createElement("div");
  dragFollowerElement.id = "dragFollower";
  document.body.appendChild(dragFollowerElement);
  populateTimeDropdown("time-cpu");
  populateTimeDropdown("time-pvp");
  populateTimeDropdown("time-online");
  attachEventListeners();
}

initializeApp();
