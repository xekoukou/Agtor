#import "common.typ": *

#show: init-color-my-agda


=== *&*-Structure

/*
```agda
{-# OPTIONS --safe --without-K --exact-split #-}

open import MLTT.Spartan
open import MLTT.List
open import UF.Subsingletons

open import PredP
open Pred
open Pred₂
open ΣPred
open import Lists
```
*/
#box-code()[
```agda
module &-Structure (Msg : 𝓤 ̇) (Secret : 𝓤 ̇  ) where
```
]

/*
```agda
open import Msg-Pred Msg Secret
open import Msg-Pred-properties Msg Secret
```
*/

As we saw in our example of our three villages in @villages, each village was described by a number of
msg predicates, that were either an `actor` or a `msg`.

An actor is reacting to a msg, while a msg is emitting information to an actor. Let us thus
distinguish the msg predicates by their type of action.

#box-code()[
```agda
data Is-acting : 𝓤₀ ̇ where
 is-reacting : Is-acting
 is-emitting : Is-acting
```
]

Each MType with their polarity will simply be called an element type or `EType`, because most of the time they are part of a whole.

#box-code()[
```agda
EType : ∀ 𝓥 → 𝓤 ⊔ 𝓥 ⁺ ̇
EType 𝓥 = MType 𝓥 × Is-acting
```
]

We are now ready to define the &-structure of a `system`. The &-structure of a system is a predicate
that describes all its `ETypes` at any given moment. The `&` symbol is used because a system was
created by conjoining multiple elements or other systems together.

#note()[TODO: At the moment, we do not define any properties of the &-Struct]
#box-code()[
```agda

&-has-prop : ∀ 𝓥 𝓦 → ((EType 𝓥) Pred 𝓦) Pred (𝓤 ⊔ 𝓥 ⁺ ⊔ 𝓦)
&-has-prop 𝓥 𝓦 P = 𝟙

&-Struct : ∀ 𝓥 𝓦 → 𝓤 ⊔ 𝓥 ⁺ ⊔ 𝓦 ⁺ ̇
&-Struct 𝓥 𝓦 = Σ (&-has-prop 𝓥 𝓦)
```
]
