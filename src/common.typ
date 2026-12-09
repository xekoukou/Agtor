#import "@preview/color-my-agda:0.2.0": init-color-my-agda
#import "./packages/fletcher/exports.typ" as fletcher: diagram, node, edge
#import "@preview/marginalia:0.3.1" as marginalia: note, notefigure, wideblock

#let dash = (paint : teal.mix(black) , thickness: 0.07em , dash: "dashed")
#let box-theory(t) = box(fill:olive.lighten(90%), radius: 0.5em , inset:0.5em , t)
#let box-code(t) = box(fill: yellow.lighten(90%) , radius: 0.5em , inset:0.5em , t)