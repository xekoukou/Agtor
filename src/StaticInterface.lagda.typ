#import "common.typ" : *


== A Stable Interface

Let us assume that we have two communities. One is a coastal village, named Poseidonia, and the
other is a mountain village, called Ourania. They each produce specific products and have specific
needs. The simplest solution would be to write them down so as to check whether they can exchange
goods:

#figure(
 diagram(
   let bl = blue.lighten(80%),
   let gr = green.lighten(80%),
   let msg = teal.mix(blue.lighten(40%)),
   let actor = teal.mix(fuchsia),
   spacing:8pt,
   node-inset: 8pt,     // padding around node body
   node-corner-radius: 10pt,
   node-fill: teal.mix(fuchsia),
   node-shape: rect,

   node((0,0) , align(bottom)[Poseidonia] , rowspan: 4, colspan: 4,
     fill: bl, extrude: 4pt, layer: -1),
   node((0,0), [fish], name: <sight> , fill: msg),
   node((1,0), [octapus], name: <sight> , fill: msg),
   node((0,1), [potatos], name: <sight> , fill: actor),

   node((12 ,0), align(bottom)[Ourania] , rowspan: 4, colspan: 4,
     fill: gr, extrude: 4pt, layer: -1),
   node((12,0), [fish], name: <sight> , fill: actor),
   node((13,0), [wood], name: <sight> , fill: msg),
   node((12,1), [cherries], name: <sight> , fill: msg),

),
caption: [A diagram of a static interface of msgs and actors.]
)

Poseidonia has fish and octupus while it wants potatos. Ourania needs fish and it can provide wood and cherries. What this model describes is the information that those communities want to share between each other. Let us thus , for a moment,  say that they exchange information through text.


```agda
Hello : Set
```

#figure(
 diagram(
  spacing: (1cm, 4mm), // column and row gutter
  node-inset: 8pt,     // padding around node body
  node-fill: teal.mix(fuchsia),
  edge-stroke: 2pt + gray,
  node((0,0))[A], edge(), node((1,0))[B],
  node((2,1))[C], node((2,-1), fill: orange)[D],
  edge((1,0), (2,1), bend: 45deg),
  edge((1,0), "=>", (2,-1), stroke: 1pt + black),
 ),
caption: [Hello]
)


#diagram(
  spacing: 4pt,
  node-stroke: 1pt,
  node-fill: white,
  node-corner-radius: 2pt,
  node((0,0), [Sight], name: <sight>),
  node((1,0), [Sound]),
  node((2,0), [Smell], name: <smell>),
  node((0,1), [Senses], colspan: 3),
  node((0,0), rowspan: 2, colspan: 3,
    fill: yellow, extrude: 4pt, layer: -1),
)
