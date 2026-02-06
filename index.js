// Binary Space Partitioning Dungeon Visualizer
// --------------------------------------------------
// This file is written to be readable for students.
// The high-level steps are:
// 1. Represent the dungeon as a BSP tree of rectangles.
// 2. Repeatedly split rectangles along their longest axis.
// 3. Animate each split on a canvas.
// 4. After splitting, place a random room inside each leaf.
// 5. Connect sibling rooms with hallways.

(() => {
  // --------------------------------------------------
  // Configuration
  // --------------------------------------------------

  const MAX_DEPTH = 6;

  // A region must be at least this many pixels wide/tall to be split.
  const MIN_REGION_SIZE = 40;

  // Split position is chosen between 30% and 70% along the longest side.
  const SPLIT_MARGIN_MIN = 0.3;
  const SPLIT_MARGIN_MAX = 0.7;

  // Room sizes: padding range is wide so room size varies a lot.
  const ROOM_PADDING_MIN = 4;
  const ROOM_PADDING_MAX = 38;
  // Per-room size factor: each room uses 50–100% of the available space after padding.
  const ROOM_SIZE_FACTOR_MIN = 0.5;
  const ROOM_SIZE_FACTOR_MAX = 1;
  const MIN_ROOM_SIZE = 16;

  // Animation settings (in milliseconds).
  const SPLIT_ANIM_DURATION = 105;
  const AUTO_STEP_DELAY = 60;

  // Colors
  const COLORS = {
    background: "#020617",
    partitionStroke: "rgba(96,165,250,0.85)", // leaf outlines
    partitionFill: "rgba(37,99,235,0.08)",
    internalStroke: "rgba(59,130,246,0.45)", // optional internal regions
    splitLine: "rgba(239,246,255,0.9)",
    splitGlow: "rgba(129,140,248,0.7)",
    roomFill: "rgba(45,212,191,0.2)",
    roomStroke: "rgba(34,197,94,0.9)",
    hallway: "rgba(248,250,252,0.95)",
  };

  // --------------------------------------------------
  // Canvas setup
  // --------------------------------------------------

  const canvas = document.getElementById("bsp-canvas");
  /** @type {CanvasRenderingContext2D | null} */
  const ctx = canvas.getContext("2d");
  if (!ctx) {
    // If the browser doesn't support canvas, we can't do anything else.
    return;
  }

  const stepBtn = document.getElementById("step-btn");
  const autoBtn = document.getElementById("auto-btn");
  const resetBtn = document.getElementById("reset-btn");
  const roomsBtn = document.getElementById("rooms-btn");
  const statusText = document.getElementById("status-text");
  const minDepthInput = document.getElementById("min-depth");
  const splitProbInput = document.getElementById("split-prob");
  const splitProbValue = document.getElementById("split-prob-value");

  // We keep the logical coordinate system equal to the canvas size.
  const W = canvas.width;
  const H = canvas.height;

  // --------------------------------------------------
  // BSP node representation
  // --------------------------------------------------

  /**
   * A BSP node represents a rectangle in canvas space.
   * @typedef {Object} BspNode
   * @property {number} x
   * @property {number} y
   * @property {number} width
   * @property {number} height
   * @property {number} depth
   * @property {BspNode | null} left
   * @property {BspNode | null} right
   * @property {{x:number,y:number,width:number,height:number} | null} room
   */

  /** @type {BspNode | null} */
  let root = null;

  /** All current leaf nodes (no children). */
  /** @type {BspNode[]} */
  let leaves = [];

  // Global interaction state
  let isAnimating = false;
  let autoMode = false;
  let roomsPlaced = false;
  /** Timeout id for the next auto step so we can cancel it when stopping. */
  let autoTimeoutId = null;

  // --------------------------------------------------
  // Utility helpers
  // --------------------------------------------------

  /**
   * Create a new BSP node.
   * @param {number} x
   * @param {number} y
   * @param {number} width
   * @param {number} height
   * @param {number} depth
   * @returns {BspNode}
   */
  function makeNode(x, y, width, height, depth) {
    return {
      x,
      y,
      width,
      height,
      depth,
      left: null,
      right: null,
      room: null,
    };
  }

  /**
   * Return true if this node is a leaf (no children).
   * @param {BspNode} node
   */
  function isLeaf(node) {
    return !node.left && !node.right;
  }

  /**
   * Return true if this node can be split further.
   * Takes depth and size into account.
   * @param {BspNode} node
   */
  function canSplit(node) {
    if (!isLeaf(node)) return false;
    if (node.depth >= MAX_DEPTH) return false;
    return (
      node.width >= MIN_REGION_SIZE * 2 ||
      node.height >= MIN_REGION_SIZE * 2
    );
  }

  /**
   * Choose split axis and position for a node.
   * - axis: "vertical" means split into left/right
   * - axis: "horizontal" means split into top/bottom
   * @param {BspNode} node
   * @returns {{axis:"vertical"|"horizontal", position:number} | null}
   */
  function chooseSplit(node) {
    const horizontalIsLongest = node.width >= node.height;
    /** @type {"vertical" | "horizontal"} */
    const axis = horizontalIsLongest ? "vertical" : "horizontal";

    if (axis === "vertical") {
      const min = node.x + node.width * SPLIT_MARGIN_MIN;
      const max = node.x + node.width * SPLIT_MARGIN_MAX;
      if (max - min < MIN_REGION_SIZE) return null;
      const position = randRange(min, max);
      const leftWidth = position - node.x;
      const rightWidth = node.x + node.width - position;
      if (leftWidth < MIN_REGION_SIZE || rightWidth < MIN_REGION_SIZE)
        return null;
      return { axis, position };
    } else {
      const min = node.y + node.height * SPLIT_MARGIN_MIN;
      const max = node.y + node.height * SPLIT_MARGIN_MAX;
      if (max - min < MIN_REGION_SIZE) return null;
      const position = randRange(min, max);
      const topHeight = position - node.y;
      const bottomHeight = node.y + node.height - position;
      if (topHeight < MIN_REGION_SIZE || bottomHeight < MIN_REGION_SIZE)
        return null;
      return { axis, position };
    }
  }

  /**
   * Random float in [min, max].
   */
  function randRange(min, max) {
    return min + Math.random() * (max - min);
  }

  /**
   * Random integer in [min, max] inclusive.
   */
  function randInt(min, max) {
    return Math.floor(randRange(min, max + 1));
  }

  /**
   * Find the leaf node that contains a point (x, y), or null.
   * @param {number} x
   * @param {number} y
   * @returns {BspNode | null}
   */
  function findLeafAt(x, y) {
    for (const leaf of leaves) {
      if (
        x >= leaf.x &&
        x <= leaf.x + leaf.width &&
        y >= leaf.y &&
        y <= leaf.y + leaf.height
      ) {
        return leaf;
      }
    }
    return null;
  }

  /**
   * Return an array of all leaf nodes reachable from root.
   * (Used when rebuilding leaf list from tree.)
   * @param {BspNode | null} node
   * @param {BspNode[]} out
   */
  function collectLeaves(node, out) {
    if (!node) return;
    if (isLeaf(node)) {
      out.push(node);
    } else {
      collectLeaves(node.left, out);
      collectLeaves(node.right, out);
    }
  }

  // --------------------------------------------------
  // Splitting and animation
  // --------------------------------------------------

  /**
   * Perform an animated split of a node, if possible.
   * - Picks split axis + position.
   * - Animates the split line.
   * - Creates children and updates leaf list.
   * @param {BspNode} node
   * @param {() => void} onDone
   */
  function splitNodeAnimated(node, onDone) {
    if (!canSplit(node)) {
      onDone();
      return;
    }
    const splitInfo = chooseSplit(node);
    if (!splitInfo) {
      onDone();
      return;
    }

    const { axis, position } = splitInfo;
    isAnimating = true;
    setStatus(`Splitting depth ${node.depth} ${axis}...`);

    const startTime = performance.now();

    /**
     * Draw the animation frame.
     * We always draw the current static tree first,
     * then overlay the growing split line on top.
     */
    function frame(now) {
      const t = Math.min(1, (now - startTime) / SPLIT_ANIM_DURATION);

      drawTree(); // base

      ctx.save();
      ctx.shadowColor = COLORS.splitGlow;
      ctx.shadowBlur = 8;
      ctx.lineWidth = 3;
      ctx.strokeStyle = COLORS.splitLine;

      ctx.beginPath();
      if (axis === "vertical") {
        const yStart = node.y;
        const yEnd = node.y + node.height * t;
        const x = position;
        ctx.moveTo(x, yStart);
        ctx.lineTo(x, yEnd);
      } else {
        const xStart = node.x;
        const xEnd = node.x + node.width * t;
        const y = position;
        ctx.moveTo(xStart, y);
        ctx.lineTo(xEnd, y);
      }
      ctx.stroke();
      ctx.restore();

      if (t < 1) {
        requestAnimationFrame(frame);
      } else {
        // Finalize: actually create child nodes and update leaves.
        createChildren(node, axis, position);
        isAnimating = false;
        drawTree();
        onDone();
      }
    }

    requestAnimationFrame(frame);
  }

  /**
   * Create children for a node given axis & position.
   * This updates the global leaves array.
   * @param {BspNode} node
   * @param {"vertical"|"horizontal"} axis
   * @param {number} position
   */
  function createChildren(node, axis, position) {
    if (axis === "vertical") {
      const leftWidth = position - node.x;
      const rightWidth = node.x + node.width - position;
      node.left = makeNode(node.x, node.y, leftWidth, node.height, node.depth + 1);
      node.right = makeNode(
        position,
        node.y,
        rightWidth,
        node.height,
        node.depth + 1
      );
    } else {
      const topHeight = position - node.y;
      const bottomHeight = node.y + node.height - position;
      node.left = makeNode(node.x, node.y, node.width, topHeight, node.depth + 1);
      node.right = makeNode(
        node.x,
        position,
        node.width,
        bottomHeight,
        node.depth + 1
      );
    }

    // Update leaf list: remove the old node, add children.
    const idx = leaves.indexOf(node);
    if (idx !== -1) {
      leaves.splice(idx, 1);
    }
    if (node.left) leaves.push(node.left);
    if (node.right) leaves.push(node.right);
  }

  /**
   * Choose a splittable leaf node for "Step" or auto mode.
   * @param {boolean} forAuto - If true, exclude leaves marked skippedByAuto (used in auto run).
   * @returns {BspNode | null}
   */
  function pickSplittableLeaf(forAuto = false) {
    let candidates = leaves.filter(canSplit);
    if (forAuto) {
      candidates = candidates.filter((leaf) => !leaf.skippedByAuto);
    }
    if (candidates.length === 0) return null;
    const idx = randInt(0, candidates.length - 1);
    return candidates[idx];
  }

  /**
   * Split a specific node (used by auto when we've already chosen the leaf).
   * @param {BspNode} node
   * @param {() => void} done
   */
  function doOneSplitOn(node, done) {
    if (!canSplit(node)) {
      done();
      return;
    }
    splitNodeAnimated(node, () => {
      updateRoomsButton();
      done();
    });
  }

  // --------------------------------------------------
  // Drawing functions
  // --------------------------------------------------

  function clearCanvas() {
    ctx.save();
    ctx.fillStyle = COLORS.background;
    ctx.fillRect(0, 0, W, H);
    ctx.restore();
  }

  /**
   * Draw all regions and rooms/hallways.
   */
  function drawTree() {
    clearCanvas();

    if (!root) return;

    // Draw all leaf regions.
    ctx.save();
    ctx.lineWidth = 1.2;
    for (const leaf of leaves) {
      ctx.fillStyle = COLORS.partitionFill;
      ctx.strokeStyle = COLORS.partitionStroke;
      ctx.beginPath();
      ctx.rect(leaf.x + 0.5, leaf.y + 0.5, leaf.width - 1, leaf.height - 1);
      ctx.fill();
      ctx.stroke();
    }
    ctx.restore();

    // Draw rooms (if placed) and hallways.
    if (roomsPlaced) {
      drawRoomsAndHallways();
    }
  }

  /**
   * Recursively traverse to draw hallways between sibling rooms.
   * Rooms themselves are drawn from the leaves list.
   */
  function drawRoomsAndHallways() {
    // Draw rooms in each leaf.
    ctx.save();
    for (const leaf of leaves) {
      if (!leaf.room) continue;
      const r = leaf.room;
      ctx.fillStyle = COLORS.roomFill;
      ctx.strokeStyle = COLORS.roomStroke;
      ctx.lineWidth = 1.4;
      ctx.beginPath();
      ctx.rect(r.x + 0.5, r.y + 0.5, r.width - 1, r.height - 1);
      ctx.fill();
      ctx.stroke();
    }
    ctx.restore();

    // Draw hallways: for each internal node, a line from the center of its
    // left child's space to the center of its right child's space.
    ctx.save();
    ctx.strokeStyle = COLORS.hallway;
    ctx.lineWidth = 4;
    ctx.lineCap = "round";

    function centerX(node) {
      return node.x + node.width / 2;
    }
    function centerY(node) {
      return node.y + node.height / 2;
    }

    function traverse(node) {
      if (!node || !node.left || !node.right) return;
      const lcx = centerX(node.left);
      const lcy = centerY(node.left);
      const rcx = centerX(node.right);
      const rcy = centerY(node.right);
      ctx.beginPath();
      ctx.moveTo(lcx, lcy);
      ctx.lineTo(rcx, rcy);
      ctx.stroke();
      traverse(node.left);
      traverse(node.right);
    }

    traverse(root);
    ctx.restore();
  }

  // --------------------------------------------------
  // Room placement
  // --------------------------------------------------

  function placeRooms() {
    if (!root) return;

    for (const leaf of leaves) {
      const maxPadX = Math.min(
        ROOM_PADDING_MAX,
        Math.floor(leaf.width / 3)
      );
      const maxPadY = Math.min(
        ROOM_PADDING_MAX,
        Math.floor(leaf.height / 3)
      );
      const padLeft = randInt(ROOM_PADDING_MIN, Math.max(ROOM_PADDING_MIN, maxPadX));
      const padRight = randInt(ROOM_PADDING_MIN, Math.max(ROOM_PADDING_MIN, maxPadX));
      const padTop = randInt(ROOM_PADDING_MIN, Math.max(ROOM_PADDING_MIN, maxPadY));
      const padBottom = randInt(ROOM_PADDING_MIN, Math.max(ROOM_PADDING_MIN, maxPadY));

      let roomW = leaf.width - padLeft - padRight;
      let roomH = leaf.height - padTop - padBottom;

      // Per-room size factor for more variation (50–100% of available space).
      const sizeFactor = randRange(ROOM_SIZE_FACTOR_MIN, ROOM_SIZE_FACTOR_MAX);
      roomW = Math.max(MIN_ROOM_SIZE, Math.floor(roomW * sizeFactor));
      roomH = Math.max(MIN_ROOM_SIZE, Math.floor(roomH * sizeFactor));

      // Center the room in the padded area (or nudge randomly for variety).
      const extraW = leaf.width - padLeft - padRight - roomW;
      const extraH = leaf.height - padTop - padBottom - roomH;
      const roomX = leaf.x + padLeft + randInt(0, Math.max(0, extraW));
      const roomY = leaf.y + padTop + randInt(0, Math.max(0, extraH));

      if (roomW < MIN_ROOM_SIZE || roomH < MIN_ROOM_SIZE) {
        leaf.room = null;
      } else {
        leaf.room = { x: roomX, y: roomY, width: roomW, height: roomH };
      }
    }

    roomsPlaced = true;
    drawTree();
    setStatus("Rooms and hallways placed.");
  }

  // --------------------------------------------------
  // Interaction / control logic
  // --------------------------------------------------

  function setStatus(text) {
    if (statusText) {
      statusText.textContent = text;
    }
  }

  function setButtonsEnabled(enabled) {
    if (stepBtn) stepBtn.disabled = !enabled;
    if (autoBtn) autoBtn.disabled = !enabled && !autoMode;
    if (resetBtn) resetBtn.disabled = !enabled;
  }

  function updateRoomsButton() {
    if (!roomsBtn) return;
    const hasAtLeastOneLeaf = leaves.length > 0;
    roomsBtn.disabled = !hasAtLeastOneLeaf;
  }

  function resetAll() {
    stopAuto();
    isAnimating = false;
    roomsPlaced = false;

    root = makeNode(0, 0, W, H, 0);
    leaves = [root];

    updateRoomsButton();
    setStatus("Ready. Click, step, or auto-split.");
    drawTree();
  }

  /**
   * Perform one step split (used by Step button and auto mode).
   * @param {() => void} done
   */
  function doOneSplit(done) {
    if (!root) {
      done();
      return;
    }
    const node = pickSplittableLeaf();
    if (!node) {
      setStatus("No more splittable regions (max depth or size reached).");
      done();
      return;
    }
    splitNodeAnimated(node, () => {
      updateRoomsButton();
      done();
    });
  }

  /** Min depth 0–MAX_DEPTH; skip probability only applies at depth >= this (read from UI). */
  function getMinDepth() {
    if (!minDepthInput) return 0;
    const raw = minDepthInput.value;
    if (raw === "" || raw === undefined) return 0;
    const d = parseInt(String(raw).trim(), 10);
    if (Number.isNaN(d)) return 0;
    return Math.max(0, Math.min(MAX_DEPTH, d));
  }

  /** Split probability 0–1 for auto mode (read from UI). */
  function getSplitProbability() {
    if (!splitProbInput) return 1;
    const raw = splitProbInput.value;
    if (raw === "" || raw === undefined) return 1;
    const p = parseFloat(String(raw).trim(), 10);
    if (Number.isNaN(p)) return 1;
    return Math.max(0, Math.min(1, p / 100));
  }

  function runAutoSplitLoop() {
    if (!autoMode) return;
    if (isAnimating) {
      requestAnimationFrame(runAutoSplitLoop);
      return;
    }
    // Only consider leaves we haven't skipped this run; if none left, we're done.
    const node = pickSplittableLeaf(true);
    if (!node) {
      stopAuto();
      setStatus("Auto complete – all regions split or skipped.");
      return;
    }
    const minDepth = getMinDepth();
    // Only apply skip probability once we've reached min depth; below that we always split.
    const doSplit =
      node.depth < minDepth
        ? true
        : Math.random() < getSplitProbability();
    if (doSplit) {
      doOneSplitOn(node, afterStep);
    } else {
      node.skippedByAuto = true;
      setStatus("Auto (skipped this region)");
      afterStep();
    }
    function afterStep() {
      if (!autoMode) return;
      autoTimeoutId = setTimeout(runAutoSplitLoop, AUTO_STEP_DELAY);
    }
  }

  function stopAuto() {
    autoMode = false;
    if (autoTimeoutId != null) {
      clearTimeout(autoTimeoutId);
      autoTimeoutId = null;
    }
    if (autoBtn) autoBtn.textContent = "Auto split";
  }

  // --------------------------------------------------
  // Event wiring
  // --------------------------------------------------

  // Canvas click => split the leaf under the cursor.
  canvas.addEventListener("click", (ev) => {
    if (isAnimating) return;
    if (!root) return;
    // If auto mode is running, ignore manual clicks.
    if (autoMode) return;

    const rect = canvas.getBoundingClientRect();
    const scaleX = canvas.width / rect.width;
    const scaleY = canvas.height / rect.height;
    const x = (ev.clientX - rect.left) * scaleX;
    const y = (ev.clientY - rect.top) * scaleY;

    const leaf = findLeafAt(x, y);
    if (!leaf) {
      setStatus("Click inside a region to split it.");
      return;
    }
    if (!canSplit(leaf)) {
      setStatus("That region is already too small or at max depth.");
      return;
    }

    roomsPlaced = false; // invalidate previous rooms
    splitNodeAnimated(leaf, () => {
      updateRoomsButton();
    });
  });

  if (stepBtn) {
    stepBtn.addEventListener("click", () => {
      if (isAnimating) return;
      autoMode = false;
      if (autoBtn) autoBtn.textContent = "Auto split";
      roomsPlaced = false;
      doOneSplit(() => {});
    });
  }

  if (autoBtn) {
    autoBtn.addEventListener("click", () => {
      if (!root) return;
      if (autoMode) {
        // Stopping: always allow, cancel any pending step
        stopAuto();
        setStatus("Auto stopped. You can continue stepping or clicking.");
        roomsPlaced = false;
        return;
      }
      if (isAnimating) return;
      autoMode = true;
      roomsPlaced = false;
      autoBtn.textContent = "Stop auto";
      setStatus("Auto-splitting...");
      runAutoSplitLoop();
    });
  }

  if (resetBtn) {
    resetBtn.addEventListener("click", () => {
      resetAll();
    });
  }

  if (roomsBtn) {
    roomsBtn.addEventListener("click", () => {
      if (!root) return;
      if (isAnimating) return;
      autoMode = false;
      if (autoBtn) autoBtn.textContent = "Auto split";

      placeRooms();
    });
  }

  // Split probability slider: update label when value changes.
  if (splitProbInput && splitProbValue) {
    function updateSplitProbLabel() {
      splitProbValue.textContent = splitProbInput.value + "%";
    }
    splitProbInput.addEventListener("input", updateSplitProbLabel);
    updateSplitProbLabel();
  }

  // Space bar => step split
  window.addEventListener("keydown", (ev) => {
    if (ev.code === "Space") {
      ev.preventDefault();
      if (stepBtn && !stepBtn.disabled) {
        stepBtn.click();
      }
    }
  });

  // --------------------------------------------------
  // Initialization
  // --------------------------------------------------

  resetAll();
})();

