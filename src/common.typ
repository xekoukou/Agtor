#import "@preview/color-my-agda:0.2.0": init-color-my-agda
#import "./packages/fletcher/exports.typ" as fletcher: diagram, node, edge
#import "@preview/marginalia:0.3.1" as marginalia: note, notefigure, wideblock
#import "@preview/thmbox:0.3.0": thmbox-init , definition , proposition , axiom



#let box-theory(t) = box(fill:olive.lighten(90%), radius: 0.5em , inset:0.5em , t)
#let box-code(t) = box(fill: yellow.lighten(90%) , radius: 0.5em , inset:0.5em , t)
#let box-ref-code(t) = box(fill:aqua.lighten(90%), radius: 0.5em , inset:0.5em , t)

#let dash = (paint : teal.mix(black) , thickness: 0.07em , dash: "dashed")
#let line = (paint : teal.mix(black) , thickness: 0.07em)
#let dotted = (paint : teal.mix(black) , thickness: 0.07em , dash: "dotted")
#let bl = blue.lighten(80%)
#let gr = green.lighten(80%)
#let ye = yellow.lighten(80%)
#let msg = teal.mix(blue.lighten(40%))
#let actor = teal.mix(fuchsia)
