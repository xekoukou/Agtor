#import "common.typ" : *

/*
```agda
{-# OPTIONS --without-K --exact-split #-}

open import MLTT.Spartan renaming (𝟚 to Msg-or-Actor ; ₀ to ₘ ; ₁ to ₐ)
open import MLTT.Athenian
open import String

module StaticInterface where
```
*/

== Introduction

In @compLev , we articulated what we need in order to specify communication between communities. It
is my hope that we will be able to describe the physical environment with the same specification
language.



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

- There is no guarantee that you will receive the correct type of mail. 

Another example from the physical world is the *classified ads* in a newspaper. Here you send a msg to
a very specific audience, but it is to more than one people. You may have a job offering, or a house
to lend. Here, we do not have an address, more than one people receive it but we do not want people
who are not qualified to respond to us.

#box-theory()[
In computer programming, we are really interested in only receiving msgs that we can process and
react to.  This is in generall called *type safety*. In our model, we will have two types of entities,
*msgs* and *actors* that have a mailbox and react to the messages they receive. Msgs can be viewed as
toy blocks, because they are classified due to their type. The mailbox of an actor, is like the
wooden shape shorter, because it only accepts the blocks with the correct shape.
]
=== A tail of three villages

Let us look at an example that might elucidate what we are trying to achieve.  Let us have three
villages , Posseidonia, Ourania and Potnia, that want to communicate with each other, to express
their needs and produce.

#figure(
 diagram(
   spacing:2em,
   node-inset: 0.7em,     // padding around node body
   node-corner-radius: 0.7em,
   node-shape: rect,

   node((0,0), [fish], name: <pos-fish> , fill: msg),
   node((1,0), [wood], name: <pos-wood> , fill: actor),
   node((0,1), [potatoes], name: <pos-potatoes> , fill: actor , stroke: dash),

   node(enclose: (<pos-fish>, <pos-potatoes>, <pos-wood>), align(bottom + right)[Posseidonia],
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
) <three-villages-1>

The blue squares in our diagram represent msgs that are waiting to be delivered or they are on their
way to their destination. The fuchsia squares are the actors that are waiting to receive a msg of
the correct type.

#box-code[
```agda
Msg = String × ℕ
```
]

In our example, our msg consists of two parts, a string which we will use as a tag to distinguish
between msgs, and a number that is the quantity of the commodity that is available.

#box-code[
```agda
fish-tag = "I have fish"
wood-tag = "I have wood"
potatoes-tag = "I have potatoes"
cherries-tag = "I have cherries"
corn-tag = "I have corn"

_to-Type : Bool → 𝓤₀ ̇ 
_to-Type true = 𝟙
_to-Type false = 𝟘

msg-has-tag? : String → Msg →  Bool 
msg-has-tag? tag2 (tag1 , quantity) = tag2 ≈? tag1

T-msg-has-tag? : String → Msg → 𝓤₀ ̇ 
T-msg-has-tag? tag msg = (msg-has-tag? tag msg) to-Type
```
]

This is our function that checks whether the msg has the correct tag. The second function is a bit
more tricky. It lifts the bool value into the type system. If it is false, in order to process the
msg that arrived, we need to provide a proof of the
#link("https://en.wikipedia.org/wiki/Type_theory#Intuitionistic_logic")[empty type] which is
impossible, thus we do nothing.

#box-code[
```agda

Msg-Predicate : 𝓤₁ ̇
Msg-Predicate = Msg → 𝓤₀ ̇

module three-villages-1 where
 posseidonia-list-of-predicates : List (Msg-Predicate × Msg-or-Actor)
 posseidonia-list-of-predicates =
  T-msg-has-tag? fish-tag , ₘ ∷ T-msg-has-tag? wood-tag , ₐ ∷ T-msg-has-tag? potatoes-tag , ₐ ∷ []
 
 potnia-list-of-predicates : List (Msg-Predicate × Msg-or-Actor)
 potnia-list-of-predicates =
  T-msg-has-tag? corn-tag , ₘ ∷ T-msg-has-tag? wood-tag , ₘ ∷ T-msg-has-tag? fish-tag , ₐ ∷ []
 
 ourania-list-of-predicates : List (Msg-Predicate × Msg-or-Actor)
 ourania-list-of-predicates =
  T-msg-has-tag? fish-tag , ₐ ∷ T-msg-has-tag? wood-tag , ₘ ∷ T-msg-has-tag? cherries-tag , ₘ ∷ []
 
 posseidonia-pred-of-predicates : (Msg-Predicate × Msg-or-Actor) → 𝓤₁ ̇
 posseidonia-pred-of-predicates x = member x posseidonia-list-of-predicates
 
 ourania-pred-of-predicates : (Msg-Predicate × Msg-or-Actor) → 𝓤₁ ̇
 ourania-pred-of-predicates x = member x ourania-list-of-predicates
 
 potnia-pred-of-predicates : (Msg-Predicate × Msg-or-Actor) → 𝓤₁ ̇
 potnia-pred-of-predicates x = member x potnia-list-of-predicates

```
]

Here, again we have the list of msg predicates of each village, that we use to check if the msg has
the correct type. But we want to have a predicate, to lift the list into the type system. Thus, here
our predicate tells the type system that we will only deal with predicates that are members of the
list of the village.

Let us now go back to @three-villages-1. What do we see? We see that the message `fish` can be
delivered to two different actors, that there are two `wood` msgs but only one `wood` actor. At the
same time, there is no msg to deliver to the `potatoes` actor and there are msgs that cannot be
delivered to anyone because nobody wants them.

Isn't this problematic?

1. How will msgs be sent to the correct actor if there are two options?

#box-theory()[ The answer is that the implementation can send them to any of them, and the most
desirable option would be to send them at random. But we want the implementation to be fair,
something that we will discuss in the next sections.  ]

2. Won't we have undelivered msgs? Some type systems do provide the guarantee that all msgs will be
 delivered to the same number of actors #cite(label("DARDHA2017253"))#cite(label("10.1145/3607849")) and thus avoid _deadlock_ .We do not have this property.

#box-theory()[Our system is an open system. The external environment can influence our system. What
 we really want is to make sure that at least one message is delivered. This , we call _progress_.]

As we can see, we can deliver two msgs.

Let us now change things a little:


#figure(
 diagram(
   spacing:2em,
   node-inset: 0.7em,     // padding around node body
   node-corner-radius: 0.7em,
   node-shape: rect,

   node((0,0), [fish or octapus], name: <pos-fish> , fill: msg),
   node((1,0), [wood], name: <pos-wood> , fill: actor),
   node((0,1), [potatoes], name: <pos-potatoes> , fill: actor , stroke: dash),

   node(enclose: (<pos-fish>, <pos-potatoes>, <pos-wood>), align(bottom + right)[Posseidonia],
     fill: bl, layer : -1 ),

   node((2,0), [fish], name: <ou-fish> , fill: actor),
   node((3,0), [wood], name: <ou-wood> , fill: msg),
   node((2,1), [cherries], name: <ou-cherries> , fill: msg , stroke: dash),

   node(enclose: (<ou-fish>, <ou-wood> , <ou-cherries>), align(bottom + right)[Ourania],
     fill: gr, layer : -1 ),

   node((1.2,2), [corn], name: <po-corn> , fill: msg , stroke: dash),
   node((2.2,2), [wood or potatoes], name: <po-wood> , fill: msg),
   node((1.2,3), [fish], name: <po-fish> , fill: actor),

   node(enclose: (<po-corn>, <po-wood> , <po-fish>), align(bottom + right)[Potnia],
     fill: ye, layer : -1 ),

   edge-stroke: 0.12em + black.lighten(50%),

   edge(<ou-wood> , "-->", <pos-wood> , bend: 20%),
   edge(<po-wood> , "-->", <pos-wood> , bend: 10%, layer: 0, label:((body: "?" , side: bottom))),
   edge(<po-wood> , "-->", <pos-potatoes> , bend: +10%, layer: 0, label:((body: "?" , side: bottom))),
 ),
 caption: [Three villages and their interfaces.]
) <three-villages-2>

#box-code[
```agda
octopus-tag = "I have octopus"

msg-has-tags? : List String → Msg →  Bool 
msg-has-tags? (tag2 ∷ xs) msg@(tag1 , quantity) = tag2 ≈? tag1 || msg-has-tags? xs msg
msg-has-tags? [] msg = false

T-msg-has-tags? : List String → Msg → 𝓤₀ ̇ 
T-msg-has-tags? tags msg = (msg-has-tags? tags msg) to-Type

module three-villages-2 where
 posseidonia-list-of-predicates : List (Msg-Predicate × Msg-or-Actor)
 posseidonia-list-of-predicates =
  T-msg-has-tags? (fish-tag ∷ octopus-tag ∷ []) , ₘ ∷ T-msg-has-tag? wood-tag , ₐ ∷ T-msg-has-tag? potatoes-tag , ₐ ∷ []
 
 potnia-list-of-predicates : List (Msg-Predicate × Msg-or-Actor)
 potnia-list-of-predicates =
  T-msg-has-tag? corn-tag , ₘ ∷ T-msg-has-tags? (wood-tag ∷ potatoes-tag ∷ []) , ₘ ∷ T-msg-has-tag? fish-tag , ₐ ∷ []
 
 ourania-list-of-predicates : List (Msg-Predicate × Msg-or-Actor)
 ourania-list-of-predicates =
  T-msg-has-tag? fish-tag , ₐ ∷ T-msg-has-tag? wood-tag , ₘ ∷ T-msg-has-tag? cherries-tag , ₘ ∷ []
 
 posseidonia-pred-of-predicates : (Msg-Predicate × Msg-or-Actor) → 𝓤₁ ̇
 posseidonia-pred-of-predicates x = member x posseidonia-list-of-predicates
 
 ourania-pred-of-predicates : (Msg-Predicate × Msg-or-Actor) → 𝓤₁ ̇
 ourania-pred-of-predicates x = member x ourania-list-of-predicates
 
 potnia-pred-of-predicates : (Msg-Predicate × Msg-or-Actor) → 𝓤₁ ̇
 potnia-pred-of-predicates x = member x potnia-list-of-predicates

```
]

What happens now?

- Posseidonia has a msg that she has either fish or octopus. She does not know a priori. What does a
  priori mean? it means that when the application was created, we anticipated that the fisherman
  would have either fish or octopus. After the fisherman does go fishing, he will send the msg with
  the correct tag.

  #box-theory()[ The type system allows us to encode all a priori knowledge and then we try to prove
  properties for our systems, for all the possible states the systems might enter into.]

  There is a chance that the message is about _fish_ and thus be delivered to one of the actors at
  Ourania or Potnia. This is important.

 #box-theory()[Other efforts to model distributed
  systems#cite(label("DARDHA2017253"))#cite(label("10.1145/3607849")) only model interactions that
  are certain to happen. But actual systems are about interactions that might happen. Modeling those
  interactions allows us to also model our system as an open system. We can't know everything about
  the environment, thus we cannot prove that some interactions will happen. But as we will see in
  the next sections, if they do happen, we will know how our system reacts.]

- Potnia also has a msg that is more general than before. The good thing, here is that Posseidonia
  has two actors, the one can have potatoes, the other wood. In any case, one of them will get the
  message. Here even though , we do not know the exact type of produce, we are certain that the
  message will be delivered.

=== A common Secret

#figure(
 diagram(
   spacing:2em,
   node-inset: 0.7em,     // padding around node body
   node-corner-radius: 0.7em,
   node-shape: rect,

   node((0,0), [fish or octapus], name: <pos-fish> , fill: msg),
   node((1,0), [wood], name: <pos-wood> , fill: actor),
   node((0,1), [potatoes], name: <pos-potatoes> , fill: actor , stroke: dash),

   node(enclose: (<pos-fish>, <pos-potatoes>, <pos-wood>), align(bottom + right)[Posseidonia],
     fill: bl, layer : -1 ),

   node((2,0), [fish], name: <ou-fish> , fill: actor),
   node((3,0), [wood], name: <ou-wood> , fill: msg),
   node((2,1), [cherries], name: <ou-cherries> , fill: msg , stroke: dash),

   node(enclose: (<ou-fish>, <ou-wood> , <ou-cherries>), align(bottom + right)[Ourania],
     fill: gr, layer : -1 ),

   node((1.2,2), [corn], name: <po-corn> , fill: msg , stroke: dash),
   node((2.2,2), [wood or potatoes], name: <po-wood> , fill: msg),
   node((1.2,3), [fish], name: <po-fish> , fill: actor),

   node(enclose: (<po-corn>, <po-wood> , <po-fish>), align(bottom + right)[Potnia],
     fill: ye, layer : -1 ),

   node((-0.2 ,2), [wood], name: <ctx-wood> , fill: actor),
   node((0.5 ,2), [?], name: <ctx-un> , fill: actor),
   node((-0.4 ,3), [?], name: <ctx-un2> , fill: actor),
   node(enclose: (<ctx-wood> , <ctx-un> , <ctx-un2>) , align(bottom + right)[environment],
     fill: red.lighten(80%), layer : -1 ),


   edge-stroke: 0.12em + black.lighten(50%),

   edge(<ou-wood> , "-->", <pos-wood> , bend: 10%, layer: 0, label:((body: "?" , side: bottom))),
   edge(<ou-wood> , "-->", <ctx-wood> , bend: 10%, layer: 0, label:((body: "?" , side: bottom))),
 ),
 caption: [Three villages and their interfaces.]
) <three-villages-3>

Our knowledge of the environment is limited, it might have an actor that accepts the _wood_ msg and
we do not know it. Thus we cannot predict whether the msg will be delivered on Posseidonia or not,
because msgs are sent to anyone that wants them, at random. To control the scope of the message to
be delivered, we introduce _secrets_. Secrets are pieces of information ,owned by actors and msgs,
that can not be forged. They act as a form of authentication. Secrets can be sent to other actors,
and msgs will only go to the actors with the correct secrets.


#figure(
 diagram(
   spacing:2em,
   node-inset: 0.7em,     // padding around node body
   node-corner-radius: 0.7em,
   node-shape: rect,

   node((0,0), [fish or octapus], name: <pos-fish> , fill: msg),
   node((1,0), [secret-1 & wood], name: <pos-wood> , fill: actor),
   node((0,1), [potatoes], name: <pos-potatoes> , fill: actor , stroke: dash),

   node(enclose: (<pos-fish>, <pos-potatoes>, <pos-wood>), align(bottom + right)[Posseidonia],
     fill: bl, layer : -1 ),

   node((2,0), [fish], name: <ou-fish> , fill: actor),
   node((3,0), [secret-1 & wood], name: <ou-wood> , fill: msg),
   node((2,1), [cherries], name: <ou-cherries> , fill: msg , stroke: dash),

   node(enclose: (<ou-fish>, <ou-wood> , <ou-cherries>), align(bottom + right)[Ourania],
     fill: gr, layer : -1 ),

   node((1.2,2), [corn], name: <po-corn> , fill: msg , stroke: dash),
   node((2.2,2), [wood or potatoes], name: <po-wood> , fill: msg),
   node((1.2,3), [fish], name: <po-fish> , fill: actor),

   node(enclose: (<po-corn>, <po-wood> , <po-fish>), align(bottom + right)[Potnia],
     fill: ye, layer : -1 ),

   node((-0.2 ,2), [wood], name: <ctx-wood> , fill: actor),
   node((0.5 ,2), [?], name: <ctx-un> , fill: actor),
   node((-0.4 ,3), [?], name: <ctx-un2> , fill: actor),
   node(enclose: (<ctx-wood> , <ctx-un> , <ctx-un2>) , align(bottom + right)[environment],
     fill: red.lighten(80%), layer : -1 ),


   edge-stroke: 0.12em + black.lighten(50%),


   edge(<ou-wood> , "-->", <pos-wood> , bend: 10%, layer: 0, label:((body: "?" , side: bottom))),
   edge(<ou-wood> , "-->", <ctx-wood> , bend: 10%, layer: 0, label:((body: "❌" , side: center))),
 ),
 caption: [Three villages and their interfaces.]
) <three-villages-4>


== Pointwise Reducibility

We are now ready to provide our general definitions. Why do we call this _pointwise reducibility_ ?
First of all, _Reducible_ means that at least one step of computation can happen. In our case, at
least one msg can be delivered and processed by one actor. _Pointwise_ means that this is
reducibility at one specific point in time. Interfaces are not constant and we will need stronger
guarantees than pointwise reducibility to make sure that a system is reducible with another.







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
