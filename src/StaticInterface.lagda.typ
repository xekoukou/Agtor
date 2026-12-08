#import "common.typ" : *

/*
```agda
{-# OPTIONS --without-K --exact-split #-}

open import MLTT.Spartan
open import MLTT.Athenian
open import Builtin.String

module StaticInterface where
```
*/

== Introduction

In @compLev , we articulated what we need in order to specify communication between communities. It is my hope that we will be able to describe the physical environment as well.


=== Msgs and Actors with Mailboxes

#figure(
  image("ShapeShorter.jpeg", width: 40%),
  caption: [ A wooden shape sorter, by
   #link("https://commons.wikimedia.org/wiki/Special:Redirect/page/182833346")[deandisalvo]
   , CC BY-SA 2.0 
  ],
)

What is asynchronous communication anyway? One well-known example from the physical world is the
*postal service*. In the most common case, you buy a letter, you write your msg, you close it tight,
and on the the outside, you write the address to be delivered to. The postal service then takes it
and attempts to deliver it at the specified location. Some of its properties:

- There is no guarantee that msgs will be delivered, some of them will get lost.

- We need an address to send a msg.

- Anyone can send letters to anyone even if the other does not want them.

- There is no guarantee that you will receive the correct type of mail. Haven't you ever bought
  something online and you were sent the wrong item?

Another example from the physical world is the *classified ads* in a newspaper. Here you send a msg to
a very specific audience, but it is to more than one people. You may have a job offering, or a house
to lend. Here, we do not have an address, more than one people receive it but we do not want people
who are not qualified to respond to us.

In computer programming, we are really interested in only receiving msgs that we can process and
react to.  This is in generall called *type safety*. In our model, we will have two types of entities,
*msgs* and *actors* that have a mailbox and react to the messages they receive. Msgs can be viewed as
toy blocks, because they are classified due to their type. The mailbox of an actor, is like the
wooden shape shorter, because it only accepts the blocks with the correct shape.

Let us for a moment assume that our msgs are strings of text. Let us have three villages ,
Posseidonia, Ourania and Potnia, that want to communicate with each other, to express their needs
and produce.

#figure(
 diagram(
   let bl = blue.lighten(80%),
   let gr = green.lighten(80%),
   let ye = yellow.lighten(80%),
   let msg = teal.mix(blue.lighten(40%)),
   let actor = teal.mix(fuchsia),
   let dash = (paint : teal.mix(black) , dash: "dashed"),
   spacing:2em,
   node-inset: 0.7em,     // padding around node body
   node-corner-radius: 0.7em,
   node-fill: teal.mix(fuchsia),
   node-shape: rect,

   node((0,0), [fish], name: <pos-fish> , fill: msg),
   node((1,0), [wood], name: <pos-wood> , fill: actor),
   node((0,1), [potatoes], name: <pos-potatoes> , fill: actor , stroke: dash),

   node(enclose: (<pos-fish>, <pos-potatoes>, <pos-wood>), align(bottom + right)[Poseidonia],
     fill: bl, layer : -1 ),

   node((2,0), [fish], name: <ou-fish> , fill: actor),
   node((3,0), [wood], name: <ou-wood> , fill: msg),
   node((2,1), [cherries], name: <ou-cherries> , fill: msg , stroke: dash),

   node(enclose: (<ou-fish>, <ou-wood> , <ou-cherries>), align(bottom + right)[Ourania],
     fill: gr, layer : -1 ),

   node((1.2,2), [corn], name: <po-corn> , fill: msg , stroke: dash),
   node((2.2,2), [wood], name: <po-wood> , fill: msg),
   node((1.2,3), [fish], name: <po-fish> , fill: actor),

   node(enclose: (<po-corn>, <po-wood> , <po-fish>), align(bottom + right)[Potnia],
     fill: ye, layer : -1 ),

   edge-stroke: 0.12em + black.lighten(50%),
   edge(<pos-fish> , "-->", <ou-fish> , bend: 20%),
   edge(<pos-fish> , "-->", <po-fish> , bend: 10%, layer: 0),

   edge(<ou-wood> , "-->", <pos-wood> , bend: 20%),
   edge(<po-wood> , "-->", <pos-wood> , bend: 10%, layer: 0),
),
caption: [Three villages and their interfaces.]
)

```agda
Msg = {!!}
```



Poseidonia has fish and octupus while it wants potatos. Ourania needs fish and it can provide wood and cherries. What this model describes is the information that those communities want to share between each other. Let us thus , for a moment,  say that they exchange information through text.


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
