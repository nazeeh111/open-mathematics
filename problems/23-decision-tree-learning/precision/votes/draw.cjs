"use strict";
// Regenerate with node draw.cjs --write. The default compares every byte.
const {fits, cell} = require("./maps.js");
const fs = require("node:fs");
const out = require("node:path").join(__dirname, "mistakes.svg");
const ink = "#182d37", green = "#004f54", red = "#84351d";
const lines = [
  '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1000 394" width="1000" height="394" role="img" aria-labelledby="title desc">',
  '<title id="title">The last eight mistakes</title>',
  '<desc id="desc">For each pass the columns are the votes of A and B. Rows are C and D. The bottom left square is the only one with mistakes on pass two. It needs H to settle the vote.</desc>',
  '<rect width="1000" height="394" rx="10" fill="#faf9f4"/>',
  '<g text-anchor="middle" font-family="Arial, Helvetica, sans-serif">'
];
function label(x,y,text,color=ink,size=19,weight=400) {
  lines.push(`<text x="${x}" y="${y}" fill="${color}" font-size="${size}" font-weight="${weight}">${text}</text>`);
}
for (let pass=0;pass<3;pass++) {
  const start=76+pass*319, tree=fits[pass];
  label(start+109,38,"Pass "+(pass+1),ink,21,600);
  for (let i=0;i<4;i++) {
    const word = i.toString(2).padStart(2,"0");
    label(start+25+i*56,75,word);
    label(start-27,118+i*56,word);
  }
  for (let row=0;row<4;row++) for (let col=0;col<4;col++) {
    const x=start+col*56, y=85+row*56, k=cell(row,col), v=tree.cells[k];
    lines.push(`<rect x="${x}" y="${y}" width="50" height="50" rx="3" fill="${v?"#f6ddce":"#dfefeb"}"/>`);
    if (k===12) lines.push(`<rect x="${x-1}" y="${y-1}" width="52" height="52" rx="3" fill="none" stroke="${ink}" stroke-width="3"/>`);
    label(x+25,y+33,v,v?red:green,23,v?700:400);
  }
  label(start+109,342,tree.errors+" mistakes",tree.errors?red:green,23,600);
}
label(500,377,"Columns show A and B. Rows show C and D. Each square covers 16 ballots.",ink,18);
lines.push("</g>","</svg>","");
const graphic=lines.join("\n");
if (process.argv.includes("--write")) fs.writeFileSync(out,graphic);
require("node:assert/strict").equal(fs.readFileSync(out,"utf8"),graphic);
console.log("The three maps match all 48 counts from the fitted trees.");
