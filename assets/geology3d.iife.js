/* geology3d.iife.js — 礦石鑑賞箱＋明礬養晶缸。
   獨立外掛：只讀頁面上的 #modal3d、#day、.cool、#mute，拿掉這支檔案其他功能照常。
   全站只有一個立體畫面；有動作才畫，停下來或關上就不再要下一格。 */
(function () {
'use strict';
var dlg = document.getElementById('modal3d');
if (!dlg || !dlg.showModal) return;
var $ = function (s) { return document.querySelector(s); };
var $$ = function (s) { return Array.prototype.slice.call(document.querySelectorAll(s)); };
var clamp = function (v, a, b) { return Math.max(a, Math.min(b, v)); };
var lerp = function (a, b, t) { return a + (b - a) * t; };
var calm = window.matchMedia('(prefers-reduced-motion: reduce)');
var seeded = function (s) { return function () { s = (s * 16807) % 2147483647; return (s - 1) / 2147483646; }; };

/* ---------- 向量 ---------- */
var sub = function (a, b) { return [a[0] - b[0], a[1] - b[1], a[2] - b[2]]; };
var dot = function (a, b) { return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]; };
var cross = function (a, b) { return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]; };
var unit = function (a) { var l = Math.sqrt(dot(a, a)) || 1; return [a[0] / l, a[1] / l, a[2] / l]; };
var turnBy = function (q, v) {
  var u = [q[0], q[1], q[2]], t = cross(u, v), w = q[3];
  t = [t[0] * 2, t[1] * 2, t[2] * 2]; var c = cross(u, t);
  return [v[0] + w * t[0] + c[0], v[1] + w * t[1] + c[1], v[2] + w * t[2] + c[2]];
};
var spin = function (axis, a) { var s = Math.sin(a / 2), u = unit(axis); return [u[0] * s, u[1] * s, u[2] * s, Math.cos(a / 2)]; };
var join = function (a, b) {
  return [a[3] * b[0] + a[0] * b[3] + a[1] * b[2] - a[2] * b[1], a[3] * b[1] - a[0] * b[2] + a[1] * b[3] + a[2] * b[0],
    a[3] * b[2] + a[0] * b[1] - a[1] * b[0] + a[2] * b[3], a[3] * b[3] - a[0] * b[0] - a[1] * b[1] - a[2] * b[2]];
};
/* 讓 y 軸指向 d，再自轉 a */
var aim = function (d, a) {
  d = unit(d); var ax = cross([0, 1, 0], d), l = Math.sqrt(dot(ax, ax));
  var q = l < 1e-5 ? [0, 0, 0, 1] : spin(ax, Math.atan2(l, d[1]));
  return join(q, spin([0, 1, 0], a));
};
/* 平滑雜訊：岩石的坑洞和裂紋 */
var hash = function (x, y, z) { var h = Math.sin(x * 127.1 + y * 311.7 + z * 74.7) * 43758.5453; return h - Math.floor(h); };
var noise = function (x, y, z) {
  var i = Math.floor(x), j = Math.floor(y), k = Math.floor(z), s = function (t) { return t * t * (3 - 2 * t); };
  var f = s(x - i), g = s(y - j), h = s(z - k), o = 0;
  for (var c = 0; c < 8; c++) { var a = c & 1, b = (c >> 1) & 1, d = c >> 2; o += hash(i + a, j + b, k + d) * (a ? f : 1 - f) * (b ? g : 1 - g) * (d ? h : 1 - h); }
  return o;
};

/* ---------- 幾何：每個角記位置、法線、顏色、晶體自己的座標與朝向 ---------- */
var STRIDE = 19;
var ROCK = 0, AMETHYST = 1, FLUOR = 2, LABRA = 3, ALUM = 4, GLASS = 5, WATER = 6, PLAIN = 7, SKY = 8, GLOW = 9, SURF = 10, SPARK = 11;
var NOQ = [0, 0, 0, 1], NOD = [1, 1, 1];
function Mesh() { this.parts = []; this.v = []; }
Mesh.prototype.part = function (mat, fill) {
  var a = this.v.length / STRIDE; fill(this); this.parts.push({ mat: mat, first: a, count: this.v.length / STRIDE - a }); return this;
};
Mesh.prototype.dot = function (p, n, c, l, q, d) { this.v.push(p[0], p[1], p[2], n[0], n[1], n[2], c[0], c[1], c[2], l[0], l[1], l[2], q[0], q[1], q[2], q[3], d[0], d[1], d[2]); };
/* 平面三角形；core 是物體中心，用來保證法線朝外 */
Mesh.prototype.tri = function (a, b, c, col, core) {
  var n = unit(cross(sub(b, a), sub(c, a)));
  if (core && dot(n, sub(a, core)) < 0) { var t = b; b = c; c = t; n = [-n[0], -n[1], -n[2]]; }
  this.dot(a, n, col, a, NOQ, NOD); this.dot(b, n, col, b, NOQ, NOD); this.dot(c, n, col, c, NOQ, NOD);
};
/* 凸多面體晶體：tris 是自己座標裡的三角形，擺到 at、轉成 q */
Mesh.prototype.crystal = function (tris, at, q, size, col, dim) {
  for (var i = 0; i < tris.length; i++) {
    var t = tris[i], n = unit(cross(sub(t[1], t[0]), sub(t[2], t[0]))), mid = [(t[0][0] + t[1][0] + t[2][0]) / 3, (t[0][1] + t[1][1] + t[2][1]) / 3 - dim[1] * .5 * (dim[2] > 0 ? 1 : 0), (t[0][2] + t[1][2] + t[2][2]) / 3];
    var order = dot(n, mid) < 0 ? [0, 2, 1] : [0, 1, 2]; if (order[1] === 2) n = [-n[0], -n[1], -n[2]];
    n = turnBy(q, n);
    for (var k = 0; k < 3; k++) { var l = t[order[k]], p = turnBy(q, l); this.dot([p[0] * size + at[0], p[1] * size + at[1], p[2] * size + at[2]], n, col, l, q, dim); }
  }
};
/* 圓筒側面，法線平滑朝外 */
Mesh.prototype.tube = function (r0, r1, y0, y1, seg, col, cx, cz) {
  cx = cx || 0; cz = cz || 0;
  for (var i = 0; i < seg; i++) {
    var a = i / seg * Math.PI * 2, b = (i + 1) / seg * Math.PI * 2, A = [Math.cos(a), 0, Math.sin(a)], B = [Math.cos(b), 0, Math.sin(b)];
    var p = [[A[0] * r0 + cx, y0, A[2] * r0 + cz], [A[0] * r1 + cx, y1, A[2] * r1 + cz], [B[0] * r1 + cx, y1, B[2] * r1 + cz], [B[0] * r0 + cx, y0, B[2] * r0 + cz]], n = [A, A, B, B];
    [0, 1, 2, 0, 2, 3].forEach(function (k) { this.dot(p[k], n[k], col, p[k], NOQ, NOD); }, this);
  }
};
Mesh.prototype.disc = function (r0, r1, y, up, seg, col) {
  for (var i = 0; i < seg; i++) {
    var a = i / seg * Math.PI * 2, b = (i + 1) / seg * Math.PI * 2, n = [0, up, 0], at = function (t, r) { return [Math.cos(t) * r, y, Math.sin(t) * r]; };
    var p = [at(a, r0), at(a, r1), at(b, r1), at(b, r0)];
    (r0 ? (up > 0 ? [0, 2, 1, 0, 3, 2] : [0, 1, 2, 0, 2, 3]) : (up > 0 ? [0, 2, 1] : [0, 1, 2])).forEach(function (k) { this.dot(p[k], n, col, p[k], NOQ, NOD); }, this);
  }
};
/* 凹凸不平的石頭 */
Mesh.prototype.boulder = function (at, r, seg, ring, rough, col, flat) {
  var g = [], i, j, self = this;
  for (j = 0; j <= ring; j++) { g.push([]); for (i = 0; i <= seg; i++) {
    var a = (i % seg) / seg * Math.PI * 2, b = j / ring * Math.PI, n = [Math.sin(b) * Math.cos(a), Math.cos(b), Math.sin(b) * Math.sin(a)];
    var m = 1 + rough * ((noise(n[0] * 2.1 + 9, n[1] * 2.1 + 4, n[2] * 2.1 + 7) - .5) * 1.5 + (noise(n[0] * 7 + 3, n[1] * 7, n[2] * 7) - .5) * .7);
    var y = n[1] * r[1] * m; if (flat != null && y < flat) y = lerp(flat, y, .25);
    g[j].push([n[0] * r[0] * m + at[0], y + at[1], n[2] * r[2] * m + at[2]]);
  } }
  for (j = 0; j < ring; j++) for (i = 0; i < seg; i++) {
    var k = .8 + .4 * hash(i, j, 3), c = [col[0] * k, col[1] * k, col[2] * k];
    if (j) self.tri(g[j][i], g[j + 1][i], g[j][i + 1], c, at);
    if (j < ring - 1) self.tri(g[j][i + 1], g[j + 1][i], g[j + 1][i + 1], c, at);
  }
};

/* 六方柱＋六方錐，底在 y=0 */
function prism(r, h, tip) {
  var o = [], P = function (i, y) { var a = i * Math.PI / 3; return [Math.cos(a) * r, y, Math.sin(a) * r]; };
  for (var i = 0; i < 6; i++) o.push([P(i, 0), P(i, h), P(i + 1, h)], [P(i, 0), P(i + 1, h), P(i + 1, 0)], [P(i, h), [0, h + tip, 0], P(i + 1, h)]);
  return o;
}
/* 微倒角立方體：6 面＋12 條斜邊＋8 個小角 */
function cube(s, b) {
  var o = [], i = s - b, ax = [[0, 1, 2], [1, 2, 0], [2, 0, 1]], pt = function (a, x, y, z) { var v = [0, 0, 0]; v[a[0]] = x; v[a[1]] = y; v[a[2]] = z; return v; };
  var quad = function (p, q, r, t) { o.push([p, q, r], [p, r, t]); };
  ax.forEach(function (a) {
    [1, -1].forEach(function (u) {
      quad(pt(a, u * s, -i, -i), pt(a, u * s, i, -i), pt(a, u * s, i, i), pt(a, u * s, -i, i));
      [1, -1].forEach(function (w) { quad(pt(a, u * s, w * i, -i), pt(a, u * s, w * i, i), pt(a, u * i, w * s, i), pt(a, u * i, w * s, -i)); });
    });
  });
  [1, -1].forEach(function (x) { [1, -1].forEach(function (y) { [1, -1].forEach(function (z) { o.push([[x * s, y * i, z * i], [x * i, y * s, z * i], [x * i, y * i, z * s]]); }); }); });
  return o;
}
var OCTA = (function () {
  var o = [];
  [1, -1].forEach(function (x) { [1, -1].forEach(function (y) { [1, -1].forEach(function (z) { o.push([[x, 0, 0], [0, y, 0], [0, 0, z]]); }); }); });
  return o;
})();

/* ---------- 四個場景 ---------- */
function amethyst() {
  var R = seeded(20261), m = new Mesh(), N = 52;
  m.part(ROCK, function (g) { g.boulder([0, -.62, 0], [1.24, .56, 1.04], 48, 22, .3, [.17, .175, .19]); });
  m.part(AMETHYST, function (g) {
    for (var k = 0; k < N; k++) {
      var rho = Math.sqrt((k + .3) / N) * .97, a = k * 2.39996 + (R() - .5) * .5, x = Math.cos(a) * rho, z = Math.sin(a) * rho;
      var big = k < 5 ? 1 : k % 6 === 0 ? .8 : .28 + R() * .38;
      var r = lerp(.075, .19, big), h = lerp(.2, .82, big) * (1 - rho * .35), lean = rho * 1.05;
      var d = [Math.cos(a) * Math.sin(lean) + (R() - .5) * .24, Math.cos(lean), Math.sin(a) * Math.sin(lean) + (R() - .5) * .24];
      var tone = .55 + R() * .45;
      g.crystal(prism(r, h, r * (1.25 + R() * .35)), [x * 1.0, -.62 + .47 * Math.sqrt(1 - rho * rho * .86) - .08, z * .84], aim(d, R() * 6.3), 1, [tone, R(), 0], [r, h, r * 1.4]);
    }
  });
  return m;
}
function fluorite() {
  var m = new Mesh(), put = [
    { s: .6, at: [-.1, .02, 0], q: [0, 0, 0, 1], t: 0 },
    { s: .42, at: [.49, .37, .29], q: spin([1, 1, 1], 1.047), t: .37 },
    { s: .31, at: [-.56, -.31, .47], q: join(spin([0, 1, 0], .5), spin([1, 0, .3], .62)), t: .7 }
  ];
  m.part(ROCK, function (g) { g.boulder([.02, -.72, -.02], [.98, .28, .8], 40, 14, .34, [.2, .19, .18]); });
  m.part(FLUOR, function (g) { put.forEach(function (c) { g.crystal(cube(c.s, c.s * .055), c.at, c.q, 1, [c.t, 0, 0], [c.s, 0, 0]); }); });
  return m;
}
function labradorite() {
  var m = new Mesh(), n = 56, rim = [], i;
  for (i = 0; i < n; i++) { var a = i / n * Math.PI * 2, w = .84 + .3 * noise(Math.cos(a) * 1.5 + 5, Math.sin(a) * 1.5 + 5, 2) + .07 * (hash(i, 1, 1) - .5); rim.push([Math.cos(a) * 1.22 * w, Math.sin(a) * .9 * w]); }
  var ring = function (k, z, j) { return rim.map(function (p, i) { var h = j ? 1 + j * (hash(i, Math.round(z * 90), 5) - .5) : 1; return [p[0] * k * h, p[1] * k * h, z + (j ? (hash(i, 7, Math.round(k * 50)) - .5) * j * .6 : 0)]; }); };
  var rows = [ring(.965, .17, 0), ring(1, .14, .02), ring(1.05, .02, .07), ring(1.01, -.12, .08), ring(.78, -.27, .16), ring(.4, -.33, .3)], c = [.2, .215, .2];
  m.part(LABRA, function (g) { for (i = 0; i < n; i++) g.tri([0, 0, .17], rows[0][i], rows[0][(i + 1) % n], c, [0, 0, 0]); });
  m.part(ROCK, function (g) {
    for (var k = 0; k < rows.length - 1; k++) for (i = 0; i < n; i++) { var j = (i + 1) % n, A = rows[k], B = rows[k + 1]; g.tri(A[i], B[i], A[j], c, [0, 0, 0]); g.tri(A[j], B[i], B[j], c, [0, 0, 0]); }
    for (i = 0; i < n; i++) g.tri(rows[5][i], rows[5][(i + 1) % n], [0, 0, -.34], c, [0, 0, 0]);
  });
  return m;
}
/* 第幾天長到幾公釐：和版面二的懷錶同一把尺 */
var sizeAt = function (d) { return d <= 12 ? lerp(4, 6, (d - 1) / 11) : lerp(6, 15, (d - 12) / 48); };
var FLOOR = -1.24, SHARDS = (function () {
  var R = seeded(77), o = [], i;
  for (i = 0; i < 46; i++) o.push({ at: [(R() - .5) * .2, lerp(-.86, .5, i / 45), (R() - .5) * .2], s: .055 + R() * .075, w: R() * .35 });
  for (i = 0; i < 110; i++) { var r = Math.sqrt(R()) * .84, a = R() * 6.283, up = R() * R(); o.push({ at: [Math.cos(a) * r, FLOOR + .06 + up * .34 * (1 - r * .75), Math.sin(a) * r], s: .06 + R() * .085, w: .15 + R() * .6 }); }
  o.forEach(function (b) { b.q = join(spin([R() - .5, R() - .5, R() - .5], R() * 6.3), spin([0, 1, 0], R() * 6.3)); b.t = R(); });
  return o;
})();
function tank(day, fast, burst) {
  var m = new Mesh(), level = lerp(.98, .62, (day - 1) / 59), r = sizeAt(day) / 15 * .66, mid = -.22, wood = [.42, .25, .13], brass = [.75, .5, .18], cotton = [.86, .82, .72];
  m.part(PLAIN, function (g) {
    g.tube(1.2, 1.2, -1.52, -1.36, 48, wood); g.disc(0, 1.2, -1.36, 1, 48, wood); g.disc(0, 1.2, -1.52, -1, 48, wood); g.tube(1.215, 1.215, -1.42, -1.39, 48, brass);
    for (var i = 0; i < 10; i++) { var a = i / 10 * 6.2832, b = (i + 1) / 10 * 6.2832, c = function (t, x) { return [x, 1.4 + Math.cos(t) * .055, Math.sin(t) * .055]; }; g.tri(c(a, -1.25), c(b, -1.25), c(a, 1.25), wood, [0, 1.4, 0]); g.tri(c(a, 1.25), c(b, -1.25), c(b, 1.25), wood, [0, 1.4, 0]); g.tri(c(a, 1.25), c(b, 1.25), [1.25, 1.4, 0], wood, [0, 1.4, 0]); g.tri(c(a, -1.25), c(b, -1.25), [-1.25, 1.4, 0], wood, [0, 1.4, 0]); }
    g.tube(.075, .075, 1.32, 1.48, 14, cotton);
    g.tube(.014, .014, fast ? -.9 : mid + r - .02, 1.36, 8, cotton);
    if (!fast) g.tube(.028, .02, mid + r - .035, mid + r + .035, 8, cotton);
  });
  m.part(ALUM, function (g) {
    if (!fast) { g.crystal(OCTA, [0, mid, 0], NOQ, r, [1, day / 60, 0], [1, 0, 0]); return; }
    var grow = lerp(.62, 1, clamp((day - 1) / 22, 0, 1));
    SHARDS.forEach(function (b) {
      var t = clamp((burst - b.w * .7) / .32, 0, 1); if (t <= 0) return;
      var pop = t < 1 ? 1 + Math.sin(t * Math.PI) * .7 - (1 - t) : 1, fall = (1 - t) * .5;
      g.crystal(OCTA, [b.at[0], b.at[1] + fall, b.at[2]], b.q, b.s * grow * pop, [.4 + b.t * .3, 0, 1], [1, 0, 0]);
    });
  });
  m.part(WATER, function (g) { g.tube(.965, .965, FLOOR, level, 56, [0, level, 0]); });
  m.part(SURF, function (g) { g.disc(0, .965, level, 1, 56, [0, 0, 0]); });
  m.part(GLASS, function (g) { g.tube(1, 1, -1.355, 1.16, 56, [0, 0, 0]); g.tube(1, 1.07, 1.16, 1.2, 56, [1, 0, 0]); g.tube(1.07, 1.07, 1.2, 1.26, 56, [1, 0, 0]); g.tube(1.02, 1.02, -1.358, -1.3, 56, [1, 0, 0]); });
  /* 溶液裡漂著的細小結晶亮點 */
  m.part(SPARK, function (g) { var R = seeded(4099); for (var i = 0; i < 46; i++) { var rr = Math.sqrt(R()) * .86, a = R() * 6.283; g.crystal(OCTA, [Math.cos(a) * rr, lerp(FLOOR + .2, level - .12, R()), Math.sin(a) * rr], NOQ, .007 + R() * .009, [R(), 0, 0], [1, 0, 0]); } });
  return m;
}

/* ---------- 光與材質 ---------- */
var VERT = [
  'attribute vec3 aPos,aNor,aCol,aLoc,aDim; attribute vec4 aQ;',
  'uniform mat3 uR; uniform vec4 uCam; uniform float uSky; uniform vec3 uOff;',
  'varying vec3 vPos,vNor,vCol,vLoc,vDim; varying vec4 vQ;',
  'void main(){',
  ' if(uSky>.5){ vPos=aPos; vNor=vec3(0.,0.,1.); vCol=aCol; vLoc=aLoc; vDim=aDim; vQ=aQ; gl_Position=vec4(aPos.xy,.999,1.); return; }',
  ' vPos=uR*(aPos+uOff); vNor=uR*aNor; vCol=aCol; vLoc=aLoc; vDim=aDim; vQ=aQ;',
  ' float z=vPos.z-uCam.x; gl_Position=vec4(vPos.x*uCam.y/uCam.z,vPos.y*uCam.y,-1.002*z-.2,-z);',
  '}'].join('\n');
var FRAG = [
  '#ifdef GL_FRAGMENT_PRECISION_HIGH',
  'precision highp float;',
  '#else',
  'precision mediump float;',
  '#endif',
  'varying vec3 vPos,vNor,vCol,vLoc,vDim; varying vec4 vQ;',
  'uniform mat3 uR; uniform vec4 uCam; uniform vec3 uPan,uSrc,uAim; uniform float uFlash,uUV; uniform int uMat; uniform float uTank,uGlow;',
  'const vec3 WARM=vec3(1.,.76,.46), COOL=vec3(.50,.78,1.), SOFT=vec3(1.,.97,.92);',
  'const vec3 L0=vec3(-.742,.417,.525), L1=vec3(.867,.153,-.474), L2=vec3(.05,.954,.295);',
  'float hash(vec3 p){ p=fract(p*.3183099+.1); p*=17.; return fract(p.x*p.y*p.z*(p.x+p.y+p.z)); }',
  'float noise(vec3 x){ vec3 i=floor(x),f=fract(x); f=f*f*(3.-2.*f);',
  ' return mix(mix(mix(hash(i),hash(i+vec3(1,0,0)),f.x),mix(hash(i+vec3(0,1,0)),hash(i+vec3(1,1,0)),f.x),f.y),mix(mix(hash(i+vec3(0,0,1)),hash(i+vec3(1,0,1)),f.x),mix(hash(i+vec3(0,1,1)),hash(i+vec3(1,1,1)),f.x),f.y),f.z); }',
  /* 一塊長條燈板在某個方向上的亮度 */
  'float panel(vec3 d,vec3 c,vec2 h,float s){ float k=dot(d,c); if(k<=.02) return 0.; vec3 u=normalize(cross(vec3(.01,1.,.02),c)),v=cross(c,u); vec2 q=abs(vec2(dot(d,u),dot(d,v))/k); vec2 e=smoothstep(h+s,h-s*.6,q); return e.x*e.y; }',
  'float cone(vec3 p){ vec3 a=normalize(uAim-uSrc); return smoothstep(.962,.995,dot(normalize(p-uSrc),a)); }',
  /* 黑絨暗箱：暖金主燈、冷青輪廓燈、頂部柔白燈，加上手電筒的光點 */
  'vec3 env(vec3 d,float s){',
  ' vec3 c=vec3(.010,.013,.018)+vec3(.018,.022,.030)*max(d.y+.3,0.);',
  ' c+=uPan.x*WARM*(5.2*panel(d,L0,vec2(.15,.85),.05+s)+1.6*panel(d,vec3(-.30,-.36,.883),vec2(.05,.5),.05+s));',
  ' c+=uPan.y*COOL*(5.6*panel(d,L1,vec2(.17,1.1),.05+s)+1.8*panel(d,vec3(-.894,.1,-.437),vec2(.07,.9),.05+s));',
  ' c+=uPan.z*SOFT*4.2*panel(d,L2,vec2(.75,.13),.05+s);',
  ' c+=uUV*vec3(.16,.05,.50)*(.9*panel(d,L2,vec2(.8,.16),.12+s)+.5*panel(d,L1,vec2(.12,.9),.1+s));',
  ' if(uFlash>.01){ float k=max(dot(d,normalize(uSrc-vPos)),0.),w=cone(vPos); c+=uFlash*w*SOFT*(9.*pow(k,mix(260.,40.,min(s*4.,1.)))+.9*pow(k,9.)); }',
  ' return c; }',
  'vec3 lit(vec3 n,vec3 v,float g,out vec3 sp){',
  ' vec3 d=vec3(.028,.032,.040)+uPan.x*WARM*max(dot(n,L0),0.)*1.15+uPan.y*COOL*max(dot(n,L1),0.)*1.3+uPan.z*SOFT*max(dot(n,L2),0.)*.62+uUV*vec3(.07,.03,.20)*(.45+.55*max(n.y,0.));',
  ' sp=uPan.x*WARM*pow(max(dot(n,normalize(L0+v)),0.),g)+uPan.y*COOL*pow(max(dot(n,normalize(L1+v)),0.),g)+uPan.z*SOFT*.6*pow(max(dot(n,normalize(L2+v)),0.),g);',
  ' if(uFlash>.01){ vec3 l=normalize(uSrc-vPos); float w=cone(vPos)*uFlash; d+=w*SOFT*max(dot(n,l),0.)*1.25; sp+=w*SOFT*1.5*pow(max(dot(n,normalize(l+v)),0.),g); }',
  ' return d; }',
  'vec3 qr(vec4 q,vec3 v){ vec3 t=2.*cross(q.xyz,v); return v+q.w*t+cross(q.xyz,t); }',
  'vec3 toLoc(vec3 d){ return qr(vec4(-vQ.xyz,vQ.w),d*uR); }',
  'vec3 toWorld(vec3 d){ return uR*qr(vQ,d); }',
  'void hit(vec3 p,vec3 d,vec3 n,float k,inout float t,inout vec3 o){ float c=dot(n,d); if(c>1e-4){ float q=(k-dot(n,p))/c; if(q<t){ t=q; o=n; } } }',
  /* 光線在晶體裡走到哪一面才出去 */
  'float leave(vec3 p,vec3 d,out vec3 n){ float t=1e3; n=vec3(0.,1.,0.);',
  ' if(uMat==4){ for(int i=0;i<8;i++){ float f=float(i); vec3 s=vec3(mod(f,2.),mod(floor(f/2.),2.),floor(f/4.))*2.-1.; hit(p,d,s*.57735,.57735,t,n); } }',
  ' else if(uMat==2){ for(int i=0;i<3;i++){ vec3 a=i==0?vec3(1,0,0):i==1?vec3(0,1,0):vec3(0,0,1); hit(p,d,a,vDim.x,t,n); hit(p,d,-a,vDim.x,t,n); } }',
  ' else { vec2 c=vec2(.8660254,.5); float r=vDim.x*.8660254; for(int i=0;i<6;i++){ hit(p,d,vec3(c.x,0.,c.y),r,t,n); vec3 m=normalize(vec3(c.x*vDim.z,r,c.y*vDim.z)); hit(p,d,m,m.y*(vDim.y+vDim.z),t,n); c=vec2(c.x*.5-c.y*.8660254,c.x*.8660254+c.y*.5); } hit(p,d,vec3(0.,-1.,0.),0.,t,n); }',
  ' return max(t,0.); }',
  /* 螢石的同心色帶 */
  'vec3 zone(vec3 p){ vec3 q=abs(p)/vDim.x; float m=max(q.x,max(q.y,q.z)); m+=.05*(noise(p*9.)-.5); float w=.5+.5*sin(m*14.+vCol.x*5.+1.4*noise(p*3.)); vec3 c=mix(vec3(.10,.78,.52),vec3(.42,.26,.92),smoothstep(.35,.8,w)); return mix(c,vec3(.16,.72,.86),smoothstep(.72,.9,m)*(1.-smoothstep(.9,.97,m))*.8); }',
  'vec3 inside(vec3 p,vec3 d,float ior,vec3 glow){',
  ' vec3 acc=vec3(0.),thr=vec3(1.),n;',
  ' for(int i=0;i<4;i++){',
  '  float t=leave(p,d,n);',
  '  if(uMat==1){ vec3 q=p+d*t*.5; float h=clamp(q.y/(vDim.y+vDim.z),0.,1.); float k=mix(.25,1.,smoothstep(.12,.85,h))*vCol.x; vec3 s=mix(vec3(.5,.55,.45),vec3(2.0,4.6,.75),k)*t/vDim.x*.42; acc+=thr*(1.-exp(-s.y))*glow*mix(vec3(.62,.56,.70),vec3(.33,.07,.74),k)*.62; thr*=exp(-s); }',
  '  else if(uMat==2){ for(int j=0;j<4;j++){ vec3 q=p+d*t*(float(j)+.5)*.25; vec3 z=zone(q); float a=1.-exp(-t*.25/vDim.x*.66); acc+=thr*a*z*z*glow*.62; acc+=thr*a*uUV*mix(vec3(.004,.034,.80),vec3(.13,.018,.92),smoothstep(.12,.40,z.x))*.60; thr*=mix(vec3(1.),mix(z,vec3(1.),.35),a); } }',
  '  else { float fog=1.-exp(-t*.16); acc+=thr*fog*glow*vec3(.55,.72,.78); thr*=1.-fog*.6; }',
  '  p+=d*t;',
  '  if(uMat==1&&n.y<-.9){ acc+=thr*glow*vec3(.30,.27,.33); thr=vec3(0.); break; }',
  '  vec3 r=refract(d,-n,ior);',
  '  if(dot(r,r)>.01){ float f=pow(1.-max(dot(r,n),0.),5.); f=.05+.95*f;',
  '   vec3 e=i==0?vec3(env(toWorld(normalize(r+n*.022)),.03).r,env(toWorld(r),.03).g,env(toWorld(normalize(r-n*.026)),.03).b):env(toWorld(r),.05);',
  '   acc+=thr*(1.-f)*e; thr*=f; }',
  '  d=reflect(d,n); p+=d*1e-4;',
  ' }',
  ' return acc+thr*env(toWorld(d),.2)*.5; }',
  'vec3 rainbow(float x){ return clamp(vec3(abs(x*6.-3.)-1.,2.-abs(x*6.-2.),2.-abs(x*6.-4.)),0.,1.); }',
  'vec3 film(vec3 c){ c=max(c,0.); c=(c*(2.51*c+.03))/(c*(2.43*c+.59)+.14); return pow(clamp(c,0.,1.),vec3(.4545)); }',
  'void main(){',
  ' vec3 c=vec3(0.),sp; float a=1.;',
  ' if(uMat==8||uMat==9){',
  '  vec2 q=vec2(vPos.x*uCam.z,vPos.y); float r=length(q);',
  '  if(uMat==9){ float g=exp(-r*r*3.4)*uUV; gl_FragColor=vec4(vec3(.05,.16,.62)*g*vCol.x,0.); return; }',
  '  c=mix(vec3(.030,.034,.040),vec3(.006,.007,.010),smoothstep(0.,1.5,r)); c+=vec3(.006)*(noise(vec3(q*150.,1.))-.5);',
  '  c+=uPan.y*vec3(.012,.022,.034)*exp(-pow(length(q-vec2(.9,.2)),2.)*1.6)+uPan.x*vec3(.030,.020,.010)*exp(-pow(length(q-vec2(-.9,.3)),2.)*1.5);',
  '  c=mix(c,vec3(.016,.006,.050)*(1.25-min(r,1.)),uUV*.9)+uUV*vCol.x*vec3(.012,.035,.20)*exp(-r*r*1.5);',
  '  c+=uUV*(vec3(.022,.004,.070)*exp(-r*r*1.1)+uGlow*(vec3(.004,.040,.170)*exp(-r*r*3.0)+vec3(.024,.004,.072)*exp(-pow(r-.74,2.)*10.)));',
  '  c+=uTank*vec3(.010,.038,.062)*exp(-dot(q*vec2(1.5,.85),q*vec2(1.5,.85))*1.5);',
  '  vec2 e=(q-vec2(0.,-.80))/vec2(1.25,.20); float fl=exp(-dot(e,e)*1.4)*(1.-uTank); c+=fl*(uPan.x*WARM+uPan.y*COOL*.7+uPan.z*SOFT)*.05; vec2 h=(q-vec2(0.,-.80))/vec2(.62,.10); c*=1.-.75*exp(-dot(h,h))*(1.-uTank);',
  '  vec2 b=uAim.xy*uCam.y/(uCam.x-uAim.z); b.x/=1.; float l=length(q-b); c+=uFlash*SOFT*.055*(exp(-l*l*9.)+.22*exp(-l*l*3.));',
  '  gl_FragColor=vec4(film(c)+(hash(vec3(gl_FragCoord.xy,1.))-.5)/200.,1.); return; }',
  ' vec3 n=normalize(vNor),v=normalize(vec3(0.,0.,uCam.x)-vPos); float nv=max(dot(n,v),0.);',
  ' if(uMat==11){ float tw=pow(.5+.5*sin(vCol.x*47.+uR[0][0]*11.+uR[2][0]*17.+uR[1][2]*13.),5.); gl_FragColor=vec4(vec3(.62,.86,1.)*(.07+.83*tw),0.); return; }',
  ' if(uMat==0||uMat==7){',
  '  vec3 p=vLoc*(uMat==0?7.:3.); if(uMat==0){ float e=.12,b=noise(p)+.5*noise(p*2.7)+.25*noise(p*7.); vec3 g=vec3(noise(p+vec3(e,0,0))+.5*noise((p+vec3(e,0,0))*2.7),noise(p+vec3(0,e,0))+.5*noise((p+vec3(0,e,0))*2.7),noise(p+vec3(0,0,e))+.5*noise((p+vec3(0,0,e))*2.7))-(noise(p)+.5*noise(p*2.7)); n=normalize(n-uR*g*1.25); c=vCol*(.45+.75*b); c*=1.-.6*smoothstep(.62,.8,noise(p*3.1)); }',
  '  else { float w=noise(vec3(vLoc.x*4.,vLoc.y*30.,vLoc.z*30.)); c=vCol*(.8+.4*w); }',
  '  float wood=uTank*step(.3,vCol.r)*step(vCol.r,.5)*step(vCol.g,.3); if(wood>.5){ float top=step(-1.365,vLoc.y)*step(vLoc.y,-1.355); float ring=length(vLoc.xz+vec2(.21,-.13))*26.+2.6*noise(vLoc*2.6), side=vLoc.y*70.+3.*noise(vec3(vLoc.x*2.,vLoc.y*2.,vLoc.z*2.)); float g2=.5+.5*sin(mix(side,ring,top)); c=vCol*mix(.90,1.14,smoothstep(.15,.85,g2))*(.93+.14*noise(vLoc*vec3(14.,3.,14.))); c*=1.-top*.22*exp(-pow((length(vLoc.xz)-1.02)*26.,2.)); }',
  '  vec3 d=lit(n,v,uMat==0?22.:50.,sp); c=c*d+sp*(uMat==0?.10:.14+.14*wood); float er=pow(1.-nv,2.6);',
  '  c+=wood*er*(uPan.x*WARM*.16+uPan.y*COOL*.07);',
  /* 紫光燈：晶體的藍紫光反照到底座上 */
  '  if(uMat==0){ float up=max(n.y,0.), near_=exp(-dot(vLoc.xz,vLoc.xz)*.7); c+=uUV*uGlow*(vec3(.018,.050,.300)*pow(up,1.5)*(.35+near_)+vec3(.090,.020,.240)*er); c+=uUV*(1.-uGlow)*vec3(.030,.010,.085)*er; }',
  '  gl_FragColor=vec4(film(c),1.); return; }',
  ' if(uMat==5){ float f=.03+.97*pow(1.-abs(dot(n,v)),3.2); vec3 e=env(reflect(-v,n*sign(dot(n,v)+1e-4)),.04); c=e*(.035+f*.60)+vec3(.16,.30,.34)*f*(.55+vCol.x*.6); a=clamp(f*.34,0.,1.); float wall=step(vCol.x,.5)*step(0.,n.z)*smoothstep(-1.33,-1.02,vLoc.y)*(1.-smoothstep(.84,1.12,vLoc.y)); vec3 hl=vec3(.80,.93,1.)*wall*(.30*exp(-pow((n.x+.80)*13.,2.))+.10*exp(-pow((n.x+.62)*40.,2.))+.20*exp(-pow((n.x-.70)*19.,2.))); gl_FragColor=vec4(min(film(c)*.85,vec3(1.))+hl,a*.6); return; }',
  ' if(uMat==6){ float f=1.-abs(dot(n,v)),y=clamp((vLoc.y+1.24)/2.2,0.,1.); vec3 w=mix(vec3(.05,.22,.27),vec3(.16,.48,.53),y)*(.55+.75*pow(f,2.)); float ln=smoothstep(.035,.0,abs(vLoc.y-vCol.y+.018)); w*=1.+.20*sin(n.x*8.+vLoc.y*2.4)*(1.-f); w+=vec3(.02,.07,.10)*(1.-y)*(1.-f); float men=exp(-pow((vLoc.y-vCol.y+.035)*24.,2.)); gl_FragColor=vec4(w*.46+vec3(.55,.8,.82)*ln*.85+vec3(.30,.62,.70)*men*.22,.20+.2*f); return; }',
  ' if(uMat==10){ float f=.05+.95*pow(1.-abs(dot(n,v)),4.); vec3 e=env(reflect(-v,n*sign(dot(n,v)+1e-4)),.08); float rim=smoothstep(.80,.965,length(vLoc.xz)); float ring=smoothstep(.918,.945,length(vLoc.xz))*(1.-smoothstep(.958,.965,length(vLoc.xz))); gl_FragColor=vec4(film(e*(.10+f*.5))*.6+vec3(.12,.32,.35)*(.5+rim)+vec3(.55,.85,.92)*ring*.55,.34); return; }',
  ' vec3 rf=reflect(-v,n);',
  ' if(uMat==3){',
  /* 斜長石片層：片層面和切面差一個小角度，每條雙晶又各偏一點，所以會一條一條輪流亮 */
  '  vec3 p=vLoc; float s=p.x*.93+p.y*.37, id=floor(s*13.+.5*noise(p*2.)), tw=hash(vec3(id,3.,7.));',
  '  float pat=noise(p*2.3+4.)*.65+noise(p*6.)*.35, cl=p.y*.95-p.x*.32+.02*noise(p*5.), crack=smoothstep(.045,.0,abs(fract(cl*3.7)-.5))*step(.5,hash(vec3(floor(cl*3.7),floor(s*2.1),1.)))*.55;',
  '  vec3 nl=normalize(uR*normalize(vec3(-.17+(tw-.5)*.16+(pat-.5)*.10,.10,1.)));',
  '  vec3 r2=reflect(-v,nl); float ct=max(dot(nl,v),0.);',
  '  float on=uPan.x*pow(max(dot(r2,L0),0.),20.)*3.8+uPan.z*pow(max(dot(r2,L2),0.),12.)*1.2+uPan.y*(pow(max(dot(r2,L1),0.),9.)*1.5+pow(max(dot(r2,vec3(.742,.198,.640)),0.),24.)*1.4);',
  '  vec3 l=normalize(uSrc-vPos); on+=uFlash*(.05+cone(vPos))*pow(max(dot(nl,normalize(l+v)),0.),70.)*.85;',
  '  float x=clamp((1.-ct)*1.55+(pat-.42)*1.9+(tw-.5)*.22,0.,1.);',
  '  vec3 ir=mix(vec3(.01,.13,.95),vec3(.0,.40,.72),smoothstep(.0,.30,x)); ir=mix(ir,vec3(.03,.60,.20),smoothstep(.30,.58,x)); ir=mix(ir,vec3(1.,.56,.05),smoothstep(.62,.92,x));',
  '  float patch_=smoothstep(.22,.46,noise(p*1.7+vec3(2.,5.,0.))+.18*(tw-.5));',
  '  vec3 base=mix(vec3(.045,.056,.054),vec3(.10,.115,.105),noise(p*vec3(9.,3.,5.)))*(1.-crack*.6);',
  '  vec3 d=lit(n,v,300.,sp); float f=.045+.955*pow(1.-nv,5.);',
  '  c=base*(d*.62+.22*(1.-uUV))+ir*min(on,1.4)*1.75*patch_*(.6+.65*tw)*(1.-crack)+env(rf,.02)*f*.5+sp*.05;',
  '  c+=pow(1.-nv,2.6)*(uPan.y*COOL*.16+uPan.x*WARM*.08)+(1.-uUV)*(uPan.x*WARM*pow(max(dot(n,normalize(L0+v)),0.),260.)+uPan.z*SOFT*pow(max(dot(n,normalize(L2+v)),0.),260.))*.5;',
  '  gl_FragColor=vec4(film(c),1.); return; }',
  ' float ior=uMat==4?1.456:uMat==2?1.434:1.55, f0=uMat==1?.05:.036; vec3 nn=n; float edge=0.;',
  ' if(uMat==4){ vec3 q=abs(vLoc); float m=min(q.x,min(q.y,q.z)); edge=smoothstep(.030,.004,m)*(vCol.z>.5?.35:.75);',
  /* 一階一階往外長的生長紋 */
  '  if(vCol.z<.5){ float k=mix(3.,8.,vCol.y),w=fract(m*k*2.+.25*noise(vLoc*3.)); float st=smoothstep(.35,.88,w)*smoothstep(1.,.88,w); vec3 out_=q.x<q.y?(q.x<q.z?vec3(1,0,0):vec3(0,0,1)):(q.y<q.z?vec3(0,1,0):vec3(0,0,1)); nn=normalize(n+toWorld(out_*sign(vLoc))*st*.13); edge+=st*.13; } }',
  ' if(uMat==1){ float w=noise(vec3(vLoc.y*46./(.5+vDim.y),vCol.y*40.,2.)); nn=normalize(n+toWorld(vec3(0.,1.,0.))*(w-.5)*.07*step(vLoc.y,vDim.y)); }',
  ' vec3 df=lit(nn,v,uMat==2?180.:140.,sp), back=lit(-nn,v,60.,c); vec3 glow=df*.75+back*.55+vec3(.05);',
  ' vec3 p=vLoc,d=refract(toLoc(-v),toLoc(nn),1./ior); float f=f0+(1.-f0)*pow(1.-max(dot(nn,v),0.),5.);',
  ' vec3 in_=inside(p+d*1e-4,normalize(d),ior,glow);',
  ' c=in_*(1.-f)+env(reflect(-v,nn),.015)*f*1.5+sp*.55;',
  ' float rim=pow(1.-nv,3.), fr=pow(1.-abs(dot(n,v)),2.6);',
  /* 三盞燈的銳利鏡面點 */
  ' vec3 glint=uPan.x*WARM*pow(max(dot(nn,normalize(L0+v)),0.),320.)*2.2+uPan.y*COOL*pow(max(dot(nn,normalize(L1+v)),0.),220.)*2.0+uPan.z*SOFT*pow(max(dot(nn,normalize(L2+v)),0.),320.)*1.6;',
  ' if(uMat==1){ float h=clamp(vLoc.y/(vDim.y+vDim.z),0.,1.); c+=mix(vec3(.42,.36,.50),vec3(.26,.05,.60),smoothstep(.05,.75,h))*(df*.17+rim*(uPan.y*.5+.05)); c*=mix(vec3(1.),vec3(.46,.30,.95),uUV*.75);',
  '  float white_=1.-uUV*.85, lum=dot(df,vec3(.33));',
  /* 內部亮核、邊緣折射色偏 */
  '  c+=white_*pow(nv,3.)*vec3(.20,.045,.34)*(.20+.55*lum)*smoothstep(.0,.7,h); c=mix(c,c*vec3(1.22,.78,1.28),fr*.7);',
  '  c+=fr*vec3(.52,.30,.92)*(.07+.30*lum)*white_+glint*.9;',
  /* 六條稜線和尖錐底圈 */
  '  float rad=length(vLoc.xz), da=abs(fract(atan(vLoc.z,vLoc.x+1e-5)/1.0471976+.5)-.5)*1.0471976*rad; float ridge=max(smoothstep(.011,.002,da),smoothstep(.009,.002,abs(vLoc.y-vDim.y)))*step(.018,rad);',
  '  c+=ridge*vec3(.85,.70,1.)*(.035+.20*lum)*white_; }',
  ' if(uMat==2){ c+=zone(vLoc)*df*.05; c+=uUV*(vec3(.004,.03,.24)+vec3(.02,.26,1.5)*rim*1.5+vec3(.02,.10,.5)*max(nn.y,0.)*.35); vec3 q=abs(vLoc)/vDim.x; float m2=q.x+q.y+q.z-max(q.x,max(q.y,q.z))-min(q.x,min(q.y,q.z)); c+=smoothstep(.93,.97,m2)*(df*vec3(.20,.30,.30)+uUV*vec3(.03,.30,1.4));',
  '  c+=(1.-uUV)*(fr*vec3(.20,.78,.72)*(.10+.34*dot(df,vec3(.33)))+pow(nv,4.)*(1.-smoothstep(.1,.9,m2))*vec3(.02,.07,.09));',
  /* 紫光燈：中心幽藍青、邊緣電光紫 */
  '  float core=pow(clamp(1.-m2,0.,1.),.9), lip=smoothstep(.48,.95,m2); c*=1.-uUV*.52*(1.-smoothstep(.93,.97,m2)*.5);',
  '  c+=uUV*(vec3(.000,.235,.600)*core+vec3(.110,.004,.520)*lip+vec3(.130,.010,.560)*fr);',
  '  c+=glint*.9*(1.-uUV*.8); }',
  ' if(uMat==4){ float hg=clamp(vLoc.y*(vCol.z>.5?.5:.62)+.5,0.,1.), lum=dot(df,vec3(.33));',
  /* 半透明冰晶：下深上白的內部漸層、強晶面反光 */
  '  vec3 ice=mix(vec3(.07,.24,.38),vec3(.62,.82,.92),hg); c=c*.62+ice*(.10+.46*lum)+vec3(.10,.22,.30)*pow(nv,2.);',
  '  c+=edge*vec3(.80,.95,1.)*(df*.6+.24)+fr*vec3(.66,.88,1.)*(.34+.40*lum)+rim*uPan.y*vec3(.25,.42,.5)+glint*1.5; }',
  ' gl_FragColor=vec4(film(c),1.);',
  '}'].join('\n');

/* ---------- 狀態 ---------- */
var LAMP = {
  torch: { pan: [.34, .34, .30], flash: 1, uv: 0 },
  side: { pan: [.10, 1.25, .16], flash: 0, uv: 0 },
  uv: { pan: [0, .02, 0], flash: 0, uv: 1 },
  tank: { pan: [.85, .8, .8], flash: .45, uv: 0 }
};
var KIND = {
  amethyst: { make: amethyst, off: [0, .02, 0], fit: 1.42, yaw: .35, pitch: .42, lamp: [-.12, .22], glow: .0, name: '紫水晶晶簇', c: [.55, .3, .85],
    say: { torch: '把光慢慢掃過去，六角尖柱會一根一根輪流發亮！', side: '光從後面照過來，尖端的紫色最濃，根部比較白。', uv: '紫水晶靜悄悄的，照紫光燈也不會發亮。換螢石試試看！' } },
  fluorite: { make: fluorite, off: [0, .06, 0], fit: 1.3, yaw: .62, pitch: .46, lamp: [-.1, .15], glow: 1, name: '螢石雙晶', c: [.25, .75, .65],
    say: { torch: '方方的晶體斜斜長在一起，看得到裡面綠綠紫紫的色帶嗎？', side: '邊邊亮成一條線，這是方塊磨掉一點點的小斜角。', uv: '哇！螢石照到紫光燈會發出藍色螢光，「螢光」這個詞就是從螢石來的喔！' } },
  labradorite: { make: labradorite, off: [0, 0, 0], fit: 1.28, yaw: .10, pitch: .05, lamp: [-.1, .1], glow: .0, name: '拉長石切面', c: [.25, .32, .3],
    say: { torch: '看起來灰灰的？左右轉一轉，找到會閃藍光的角度！', side: '慢慢轉，孔雀藍、翠綠、金黃會一條一條掃過去。', uv: '紫光燈下暗暗的。它的閃光要靠轉角度，切回白光再轉轉看！' } },
  tank: { off: [0, .07, 0], fit: 1.8, yaw: .5, pitch: .16, lamp: [-.25, .2], glow: .0, name: '明礬養晶缸', c: [.75, .9, .95] }
};
var FOV = 1 / Math.tan(15 * Math.PI / 180);
var open = false, kind = 'amethyst', lamp = 'torch', mesh = null, mode = '', gl = null, prog = null, loc = {}, buf = null, sky = null;
var raf = 0, last = 0, fine = 1, slow = 0, warm = 0, crawl = 0, weak = false, frames = 0, W = 1, H = 1, dirty = true, lost = false;
var yaw = 0, pitch = 0, vYaw = 0, vPitch = 0, near = 1, goal = null, beam = [0, 0], aimBeam = [0, 0], day = 1, seenDay = 1, fast = false, burst = 9;
var mix = { pan: [.34, .34, .3], flash: 1, uv: 0 };
var box = $('#darkbox'), cv = $('#gl3d'), flat = $('#flat3d'), pen = null;

/* ---------- 撥桿聲：短短的金屬喀噠，跟著頂欄靜音走 ---------- */
var ac = null;
function clack(deep) {
  var m = document.getElementById('mute'); if (m && m.getAttribute('aria-pressed') === 'true') return;
  try {
    var A = window.AudioContext || window.webkitAudioContext; if (!A) return;
    if (!ac) ac = new A();
    if (ac.state === 'suspended') { var w = ac.resume(); if (w && w.catch) w.catch(function () {}); }
    [[0, .5, 2600], [.045, .8, 1500]].forEach(function (h) {
      var t = ac.currentTime + .005 + h[0], n = Math.round(ac.sampleRate * .03), b = ac.createBuffer(1, n, ac.sampleRate), d = b.getChannelData(0);
      for (var i = 0; i < n; i++) d[i] = (Math.random() * 2 - 1) * Math.pow(1 - i / n, 5);
      var s = ac.createBufferSource(), f = ac.createBiquadFilter(), g = ac.createGain(); s.buffer = b; f.type = 'bandpass'; f.frequency.value = h[2] * (deep ? .6 : 1); f.Q.value = 1.4; g.gain.value = h[1];
      s.connect(f); f.connect(g); g.connect(ac.destination); s.start(t);
      var o = ac.createOscillator(), k = ac.createGain(); o.type = 'triangle'; o.frequency.setValueAtTime(h[2] * .3, t); o.frequency.exponentialRampToValueAtTime(90, t + .04);
      k.gain.setValueAtTime(.22 * h[1], t); k.gain.exponentialRampToValueAtTime(.0001, t + .05); o.connect(k); k.connect(ac.destination); o.start(t); o.stop(t + .06);
    });
  } catch (e) { ac = null; }
}

/* ---------- 開燈：建立唯一的立體畫面 ---------- */
var ATTR = [['aPos', 3, 0], ['aNor', 3, 3], ['aCol', 3, 6], ['aLoc', 3, 9], ['aQ', 4, 12], ['aDim', 3, 16]];
var UNI = ['uR', 'uCam', 'uSky', 'uOff', 'uPan', 'uSrc', 'uAim', 'uFlash', 'uUV', 'uMat', 'uTank', 'uGlow'];
function light() {
  /* 沒有顯示卡加速的電腦一格要算好幾秒，直接改用切面圖 */
  var opt = { antialias: true, alpha: false, depth: true, stencil: false, powerPreference: 'low-power', failIfMajorPerformanceCaveat: true };
  if (!gl) gl = cv.getContext('webgl2', opt) || cv.getContext('webgl', opt);
  if (!gl || gl.isContextLost()) throw new Error('no-gl');
  var info = gl.getExtension('WEBGL_debug_renderer_info'), chip = info ? String(gl.getParameter(info.UNMASKED_RENDERER_WEBGL)) : '';
  if (/swiftshader|llvmpipe|softpipe|software|basic render/i.test(chip)) { weak = true; throw new Error('soft-gl'); }
  var sh = function (type, src) { var s = gl.createShader(type); gl.shaderSource(s, src); gl.compileShader(s); if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) throw new Error('shader ' + gl.getShaderInfoLog(s)); return s; };
  prog = gl.createProgram(); gl.attachShader(prog, sh(gl.VERTEX_SHADER, VERT)); gl.attachShader(prog, sh(gl.FRAGMENT_SHADER, FRAG));
  ATTR.forEach(function (a, i) { gl.bindAttribLocation(prog, i, a[0]); });
  gl.linkProgram(prog); if (!gl.getProgramParameter(prog, gl.LINK_STATUS)) throw new Error('link ' + gl.getProgramInfoLog(prog));
  UNI.forEach(function (u) { loc[u] = gl.getUniformLocation(prog, u); });
  gl.useProgram(prog); ATTR.forEach(function (a, i) { gl.enableVertexAttribArray(i); });
  var q = new Mesh(); [[-1, -1], [1, -1], [1, 1], [-1, -1], [1, 1], [-1, 1]].forEach(function (p) { q.dot([p[0], p[1], 0], [0, 0, 1], [1, 0, 0], [0, 0, 0], NOQ, NOD); });
  sky = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, sky); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(q.v), gl.STATIC_DRAW);
  buf = null; mode = 'gl';
}
/* 開不了立體畫面時，用同一份幾何畫成一片一片的切面，一樣可以轉 */
function plain() { mode = 'flat'; if (!pen) pen = flat.getContext('2d'); cv.hidden = true; flat.hidden = false; dirty = true; }
function wake() {
  if (weak) { plain(); return; }
  if (mode === 'gl' && !gl.isContextLost()) return;
  try { cv.hidden = false; light(); flat.hidden = true; lost = false; dirty = true; } catch (e) { plain(); }
}
cv.addEventListener('webglcontextlost', function (e) { e.preventDefault(); lost = true; buf = null; mode = ''; if (open) { plain(); measure(); ask(); } });
cv.addEventListener('webglcontextrestored', function () { lost = false; mode = ''; if (open) { wake(); measure(); ask(); } });

/* ---------- 換標本：舊的先丟掉再放新的 ---------- */
function free() { if (buf && gl && !gl.isContextLost()) gl.deleteBuffer(buf); buf = null; }
function load() {
  dirty = false; mesh = kind === 'tank' ? tank(seenDay, fast, burst) : KIND[kind].make();
  if (mode !== 'gl') return;
  free(); buf = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, buf); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(mesh.v), gl.STATIC_DRAW);
}
function measure() {
  var d = Math.min(window.devicePixelRatio || 1, 1.5) * (mode === 'gl' ? fine : 1), c = mode === 'gl' ? cv : flat;
  W = Math.max(1, Math.round(box.clientWidth * d)); H = Math.max(1, Math.round(box.clientHeight * d));
  if (c.width !== W || c.height !== H) { c.width = W; c.height = H; }
}
function view() {
  var a = W / H, f = KIND[kind].fit, dist = f * FOV * 1.06 / Math.min(1, a * (kind === 'tank' ? 1.2 : 1.0)) * near;
  var cy = Math.cos(yaw), sy = Math.sin(yaw), cp = Math.cos(pitch), sp = Math.sin(pitch);
  /* 先左右轉、再上下轉；欄優先排列 */
  return { a: a, d: dist, R: [cy, sp * sy, -cp * sy, 0, cp, sp, sy, -sp * cy, cp * cy], hy: (dist - .4) / FOV };
}
function draw() {
  if (dirty) load();
  var V = view(); frames++;
  if (mode !== 'gl') return sketch(V);
  var k = KIND[kind], ax = beam[0] * V.hy * V.a, ay = beam[1] * V.hy;
  var bind = function (b) { gl.bindBuffer(gl.ARRAY_BUFFER, b); ATTR.forEach(function (a, i) { gl.vertexAttribPointer(i, a[1], gl.FLOAT, false, STRIDE * 4, a[2] * 4); }); };
  gl.viewport(0, 0, W, H); gl.useProgram(prog); gl.depthMask(true); gl.disable(gl.BLEND); gl.disable(gl.CULL_FACE); gl.clearColor(0, 0, 0, 1); gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
  gl.uniformMatrix3fv(loc.uR, false, V.R); gl.uniform4f(loc.uCam, V.d, FOV, V.a, 0); gl.uniform3fv(loc.uOff, k.off);
  gl.uniform3fv(loc.uPan, mix.pan); gl.uniform1f(loc.uFlash, mix.flash); gl.uniform1f(loc.uUV, mix.uv); gl.uniform1f(loc.uTank, kind === 'tank' ? 1 : 0); gl.uniform1f(loc.uGlow, k.glow);
  gl.uniform3f(loc.uAim, ax, ay, .4); gl.uniform3f(loc.uSrc, ax * .55, ay * .55 + .35, 3.9);
  var back = function (mat) { gl.disable(gl.DEPTH_TEST); gl.uniform1f(loc.uSky, 1); gl.uniform1i(loc.uMat, mat); bind(sky); gl.vertexAttrib3f(2, k.glow, 0, 0); gl.disableVertexAttribArray(2); gl.drawArrays(gl.TRIANGLES, 0, 6); gl.enableVertexAttribArray(2); gl.uniform1f(loc.uSky, 0); };
  back(SKY); gl.enable(gl.DEPTH_TEST); gl.depthFunc(gl.LEQUAL); bind(buf);
  var clear = [];
  mesh.parts.forEach(function (p) { if (p.mat === GLASS || p.mat === WATER || p.mat === SURF || p.mat === SPARK) { clear.push(p); return; } gl.uniform1i(loc.uMat, p.mat); if (p.count) gl.drawArrays(gl.TRIANGLES, p.first, p.count); });
  if (clear.length) {
    var one = function (mat, face) { clear.forEach(function (p) { if (p.mat !== mat) return; gl.uniform1i(loc.uMat, mat); if (face) { gl.enable(gl.CULL_FACE); gl.cullFace(face); } else gl.disable(gl.CULL_FACE); gl.drawArrays(gl.TRIANGLES, p.first, p.count); }); };
    gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA); gl.depthMask(false);
    /* 先畫遠的那一面，再畫近的 */
    one(GLASS, gl.FRONT); one(WATER, gl.FRONT); one(SPARK, 0); one(SURF, 0); one(WATER, gl.BACK); one(GLASS, gl.BACK);
  }
  if (k.glow && mix.uv > .01) { gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE); gl.disable(gl.CULL_FACE); back(GLOW); }
}
function sketch(V) {
  var k = KIND[kind], R = V.R, s = H / 2 * FOV, list = [], g = pen, v = mesh.v, i, j;
  g.setTransform(1, 0, 0, 1, 0, 0); g.globalAlpha = 1; g.fillStyle = mix.uv > .5 ? '#0B0618' : '#0D1114'; g.fillRect(0, 0, W, H);
  var put = function (x, y, z) { return [R[0] * x + R[3] * y + R[6] * z, R[1] * x + R[4] * y + R[7] * z, R[2] * x + R[5] * y + R[8] * z]; };
  var L = unit([beam[0] * 1.2 - .3, beam[1] + .5, 1]);
  mesh.parts.forEach(function (p) {
    for (i = p.first; i < p.first + p.count; i += 3) {
      var at = [], z = 0, o = i * STRIDE, n = put(v[o + 3], v[o + 4], v[o + 5]), see = p.mat === GLASS || p.mat === WATER || p.mat === SURF || p.mat === SPARK;
      if (!see && n[2] < -.25) continue;
      for (j = 0; j < 3; j++) { var q = put(v[o + j * STRIDE] + k.off[0], v[o + j * STRIDE + 1] + k.off[1], v[o + j * STRIDE + 2] + k.off[2]), e = s / (V.d - q[2]); at.push(W / 2 + q[0] * e, H / 2 - q[1] * e); z += q[2]; }
      var c = p.mat === ROCK || p.mat === PLAIN ? [v[o + 6], v[o + 7], v[o + 8]] : k.c, b = .3 + .85 * Math.max(0, dot(n, L)) + 1.1 * Math.pow(Math.max(0, dot(n, unit([L[0], L[1], L[2] + 1]))), 24);
      if (p.mat === LABRA) { var t = clamp(1 - Math.abs(yaw - Math.round(yaw / 6.2832) * 6.2832 - .2) * 2.2, 0, 1); c = [lerp(c[0], .2, t), lerp(c[1], .65, t), lerp(c[2], 1, t)]; }
      if (mix.uv > .5) { c = p.mat === FLUOR ? [.22, .42, 1.25] : [c[0] * .3, c[1] * .15, c[2] * .55]; if (p.mat === FLUOR) b = .75 + b * .4; }
      list.push({ z: z / 3, at: at, a: p.mat === SPARK ? .5 : p.mat === GLASS ? .05 : p.mat === WATER || p.mat === SURF ? .08 : 1, c: 'rgb(' + c.map(function (x) { return Math.round(clamp(Math.pow(x * b, .6), 0, 1) * 255); }).join(',') + ')' });
    }
  });
  list.sort(function (a, b) { return a.z - b.z; });
  list.forEach(function (t) { g.globalAlpha = t.a; g.fillStyle = g.strokeStyle = t.c; g.lineWidth = 1; g.beginPath(); g.moveTo(t.at[0], t.at[1]); g.lineTo(t.at[2], t.at[3]); g.lineTo(t.at[4], t.at[5]); g.closePath(); g.fill(); if (t.a === 1) g.stroke(); });
  g.globalAlpha = 1;
}

/* ---------- 有事才畫 ---------- */
function ask() { if (!raf && open && !document.hidden) raf = requestAnimationFrame(tick); }
function rest() { if (raf) cancelAnimationFrame(raf); raf = 0; last = 0; }
function tick(now) {
  raf = 0; if (!open) return;
  if (last && mode === 'gl') pace(now - last);
  var dt = Math.min(.05, last ? (now - last) / 1000 : .016), busy = false; last = now;
  try {
    busy = step(dt); draw();
  } catch (e) {
    /* 立體畫面出狀況就改用切面圖；切面圖也不行就安靜停下 */
    if (mode === 'gl') { try { plain(); measure(); draw(); } catch (x) { busy = false; } } else busy = false;
  }
  if (busy) ask(); else last = 0;
}
/* 舊機器跟不上就把畫面算粗一點；一格要算半秒以上就直接換成切面圖 */
function pace(ms) {
  warm++; crawl = warm > 1 && ms > 600 ? crawl + 1 : 0;
  if (crawl > 1) { weak = true; plain(); measure(); return; }
  if (warm < 4) return;
  slow = ms > 50 ? slow + 1 : Math.max(0, slow - 1);
  if (slow < 4) return;
  slow = 0;
  if (fine > .55) { fine = Math.max(.5, fine * .78); measure(); }
}
function near0(v, t) { return Math.abs(v - t) < .002; }
function step(dt) {
  var busy = false, t = kind === 'tank' ? LAMP.tank : LAMP[lamp], k = calm.matches ? 1 : 1 - Math.exp(-dt * 13), i;
  for (i = 0; i < 3; i++) { mix.pan[i] = near0(mix.pan[i], t.pan[i]) ? t.pan[i] : lerp(mix.pan[i], t.pan[i], k); if (mix.pan[i] !== t.pan[i]) busy = true; }
  ['flash', 'uv'].forEach(function (n) { mix[n] = near0(mix[n], t[n]) ? t[n] : lerp(mix[n], t[n], k); if (mix[n] !== t[n]) busy = true; });
  for (i = 0; i < 2; i++) { beam[i] = near0(beam[i], aimBeam[i]) ? aimBeam[i] : lerp(beam[i], aimBeam[i], calm.matches ? 1 : 1 - Math.exp(-dt * 20)); if (beam[i] !== aimBeam[i]) busy = true; }
  if (goal) {
    var g = calm.matches ? 1 : 1 - Math.exp(-dt * 5.5); yaw = lerp(yaw, goal[0], g); pitch = lerp(pitch, goal[1], g); near = lerp(near, goal[2], g);
    if (Math.abs(yaw - goal[0]) + Math.abs(pitch - goal[1]) + Math.abs(near - goal[2]) < .003) { yaw = goal[0]; pitch = goal[1]; near = goal[2]; goal = null; } else busy = true;
  } else if (!held.size && (vYaw || vPitch)) {
    yaw += vYaw * dt; pitch = clamp(pitch + vPitch * dt, -1.35, 1.35); var f = Math.exp(-dt * 3.4); vYaw *= f; vPitch *= f;
    if (Math.abs(vYaw) + Math.abs(vPitch) < .02) vYaw = vPitch = 0; else busy = true;
  }
  if (kind === 'tank') {
    if (seenDay !== day) { seenDay = Math.abs(seenDay - day) < .15 || calm.matches ? day : lerp(seenDay, day, 1 - Math.exp(-dt * 12)); dirty = true; if (seenDay !== day) busy = true; }
    if (fast && burst < 1.1) { burst = calm.matches ? 9 : burst + dt; dirty = true; if (burst < 1.1) busy = true; }
  }
  return busy;
}

/* ---------- 手指、滑鼠、鍵盤 ---------- */
var held = new Map(), stamp = 0;
function shine(e) { var r = box.getBoundingClientRect(); aimBeam = [clamp((e.clientX - r.left) / r.width * 2 - 1, -1, 1), clamp(1 - (e.clientY - r.top) / r.height * 2, -1, 1)]; }
box.addEventListener('pointerdown', function (e) {
  if (e.pointerType === 'mouse' && e.button) return;
  held.set(e.pointerId, [e.clientX, e.clientY]); try { box.setPointerCapture(e.pointerId); } catch (x) { /* 沒抓住也能轉 */ }
  goal = null; vYaw = vPitch = 0; stamp = e.timeStamp; shine(e); ask();
});
box.addEventListener('pointermove', function (e) {
  if (!open) return; var p = held.get(e.pointerId), lit = kind === 'tank' || lamp === 'torch';
  if (!p) { if (lit && e.pointerType === 'mouse') { shine(e); ask(); } return; }
  var dx = e.clientX - p[0], dy = e.clientY - p[1];
  if (held.size === 2) {
    held.forEach(function (o, id) { if (id !== e.pointerId) { var a = Math.hypot(p[0] - o[0], p[1] - o[1]), b = Math.hypot(e.clientX - o[0], e.clientY - o[1]); if (a > 8 && b > 8) near = clamp(near * a / b, .55, 1.5); } });
  } else {
    var dt = Math.max(.008, (e.timeStamp - stamp) / 1000), s = .0088; stamp = e.timeStamp;
    yaw += dx * s; pitch = clamp(pitch + dy * s, -1.35, 1.35);
    vYaw = clamp(lerp(vYaw, dx * s / dt, .4), -7, 7); vPitch = clamp(lerp(vPitch, dy * s / dt, .4), -5, 5); shine(e);
  }
  held.set(e.pointerId, [e.clientX, e.clientY]); ask();
});
function release(e) { if (!held.delete(e.pointerId)) return; if (e.timeStamp - stamp > 90 || calm.matches) vYaw = vPitch = 0; ask(); }
box.addEventListener('pointerup', release); box.addEventListener('pointercancel', release);
box.addEventListener('wheel', function (e) { e.preventDefault(); goal = null; near = clamp(near * Math.exp(clamp(e.deltaY * (e.deltaMode ? 24 : 1), -240, 240) * .0012), .55, 1.5); ask(); }, { passive: false });
box.addEventListener('keydown', function (e) {
  var k = { ArrowLeft: [-.16, 0], ArrowRight: [.16, 0], ArrowUp: [0, -.12], ArrowDown: [0, .12] }[e.key];
  if (k) { goal = null; yaw += k[0]; pitch = clamp(pitch + k[1], -1.35, 1.35); } else if (e.key === '+' || e.key === '=') near = clamp(near * .9, .55, 1.5); else if (e.key === '-') near = clamp(near * 1.1, .55, 1.5); else return;
  e.preventDefault(); ask();
});

/* ---------- 箱子上的字和按鈕 ---------- */
function words() {
  var t = kind === 'tank', n = Math.round(day);
  $('#t-3d').textContent = t ? '明礬養晶缸' : '礦石鑑賞箱'; $('#kinds3d').hidden = t; $('#lamps3d').hidden = t; $('#tank3d').hidden = !t;
  $('#shut3d').textContent = t ? '關上養晶缸' : '放下寶石';
  $$('#kinds3d button').forEach(function (b) { b.setAttribute('aria-pressed', String(b.dataset.kind === kind)); });
  $$('#lamps3d button').forEach(function (b) { b.setAttribute('aria-pressed', String(b.dataset.lamp === lamp)); });
  $$('#tank3d .cool3d').forEach(function (b) { b.setAttribute('aria-pressed', String((b.dataset.fast === '1') === fast)); });
  $('#day3dN').textContent = '第 ' + n + ' 天｜' + (fast ? '碎晶砂' : sizeAt(n).toFixed(n < 60 && n > 1 ? 1 : 0) + ' mm');
  $('#day3d').value = n; $('#day3d').setAttribute('aria-valuetext', '第 ' + n + ' 天');
  $('#say3d').textContent = !t ? KIND[kind].say[lamp] : fast ? '一搖又急著冷，大家搶著結晶，誰都長不大，滿瓶都是碎晶砂！' : n < 12 ? '小小晶種掛在棉線上，不搖它，讓它慢慢長。' : n < 45 ? '水慢慢變少，明礬一層一層貼上去，轉轉看晶面上的階梯紋。' : '兩座金字塔底對底合起來：數數看，8 個面、6 個尖角！';
  var label = KIND[kind].name + '，可以用手指轉，也可以按方向鍵轉'; cv.setAttribute('aria-label', label); flat.setAttribute('aria-label', label);
}
function pose(intro) {
  var k = KIND[kind]; vYaw = vPitch = 0; aimBeam = k.lamp.slice();
  if (intro && !calm.matches) { yaw = k.yaw - 1.5; pitch = k.pitch + .2; near = 1.12; } else if (!intro) yaw -= Math.round((yaw - k.yaw) / 6.28319) * 6.28319;
  goal = [k.yaw, k.pitch, 1];
}
function choose(name) { kind = name; warm = 0; dirty = true; pose(true); words(); ask(); }
function flip(name) { lamp = name; words(); ask(); }
function tellPage() {
  /* 和版面二的懷錶同步：同一天、同一種冷法 */
  var d = $('#day'), c = $('.cool[data-fast="' + (fast ? 1 : 0) + '"]');
  if (d) { d.value = day; d.dispatchEvent(new Event('input')); }
  if (c && c.getAttribute('aria-pressed') !== 'true') c.click();
}
function start(name) {
  if (open) return;
  if (name === 'tank') { var d = $('#day'), c = $('.cool[aria-pressed="true"]'); day = seenDay = d ? clamp(Number(d.value) || 1, 1, 60) : 1; fast = !!c && c.dataset.fast === '1'; burst = 0; tellPage(); } else lamp = 'torch';
  open = true; dlg.showModal(); wake(); choose(name); measure(); clack(true); ask();
}
/* 關上：停畫、把幾何丟掉、畫布縮到最小，下次再叫醒 */
dlg.addEventListener('close', function () {
  open = false; rest(); held.clear(); goal = null; vYaw = vPitch = 0; free(); mesh = null; dirty = true; cv.width = cv.height = flat.width = flat.height = 1;
  if (ac && ac.state === 'running') { var a = ac; setTimeout(function () { if (!open) { var p = a.suspend(); if (p && p.catch) p.catch(function () {}); } }, 200); }
});
$('#shut3d').addEventListener('click', function () { clack(true); dlg.close(); });
$('#face3d').addEventListener('click', function () { clack(); pose(false); ask(); });
$$('#kinds3d button').forEach(function (b) { b.addEventListener('click', function () { if (b.dataset.kind === kind) return; clack(); choose(b.dataset.kind); }); });
$$('#lamps3d button').forEach(function (b) { b.addEventListener('click', function () { clack(); flip(b.dataset.lamp); }); });
$('#day3d').addEventListener('input', function (e) { day = Number(e.target.value); words(); tellPage(); ask(); });
$$('#tank3d .cool3d').forEach(function (b) { b.addEventListener('click', function () { clack(); fast = b.dataset.fast === '1'; burst = 0; dirty = true; words(); tellPage(); ask(); }); });
document.addEventListener('visibilitychange', function () { if (document.hidden) rest(); else ask(); });
if (window.ResizeObserver) new ResizeObserver(function () { if (open) { measure(); ask(); } }).observe(box);
else window.addEventListener('resize', function () { if (open) { measure(); ask(); } });

$$('[data-open3d]').forEach(function (b) { b.hidden = false; b.addEventListener('click', function () { start(b.dataset.open3d); }); });
window.geology3d = {
  get frames() { return frames; }, get running() { return raf !== 0; }, get mode() { return mode; }, get triangles() { return mesh ? mesh.v.length / STRIDE / 3 : 0; },
  pose: function (y, p, z) { goal = null; vYaw = vPitch = 0; yaw = y; pitch = p; if (z) near = z; ask(); }
};
})();
