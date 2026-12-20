#import "common.typ": *

#show: init-color-my-agda


=== Messages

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

Looking back at our example of the three villages, what would be the most general structure of a msg?

First of all, our message will have _content_, but we will not specify its exact type.  All we can
say is that it will either have _data_ or a _secret_.

#box-code()[
```agda
module Msg (Data : 𝓤 ̇) (Secret : 𝓤 ̇) where

Content = Data + Secret
```
]

Our message will also need to have a way to authenticate itself. As we discussed, because msgs are
sent to destinations at random, we use secrets to restrict their delivery to only those actors that
have the correct secrets. Thus , here , we only need to list the secrets that are necessary for the
communication to happen. The runtime will then use those secrets to guarantee the aforementioned
property.

#box-code()[
```agda
Authentication = List Secret

```
]

The type of our msg will thus be:

#box-code()[
```agda
Msg : 𝓤 ̇
Msg = Authentication × Content
```
]
