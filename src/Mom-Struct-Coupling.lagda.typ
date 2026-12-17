#import "common.typ" : *

#show: init-color-my-agda

== Momentary Structural Coupling

Now that we have laid down our definitions, we are ready to discuss when two systems `A` and `B`
structurally guarantee that a communication step is possible at a specific moment in time.


/*
```agda
{-# OPTIONS --safe --without-K --exact-split #-}

open import MLTT.Spartan
open import UF.FunExt

open import PredP
open Pred
open Pred₂
```
*/

```agda
module Mom-Struct-Coupling (Data : 𝓤 ̇) (Secret : 𝓤 ̇  ) where
```
/*
```agda
open import Msg Data Secret
open import Msg-Pred Data Secret
open import &-Structure Data Secret
open import &-Structure-properties Data Secret
open import Structure Data Secret
open import Structure-properties Data Secret

open ΣPred
```
*/

#figure(
 diagram(
   spacing:2.3em,
   node-inset: 0.7em,     // padding around node body
   node-corner-radius: 0.7em,
   node-shape: rect,

   node((0,1), [(p-2 or p-3) and p-4], name: <m1> , fill: msg),
   node((1,1), [ p-2 ], name: <a1> , fill: actor),
   node((0,2), [ p-3 ], name: <a2> , fill: actor),

   node(enclose: (<m1>, <a1> , <a2>),
     fill: bl , layer : -1 ),


   node((2,0), [ p-1 ], name: <m2> , fill: msg),
   node((3,0), [ p-2 ], name: <a3> , fill: actor),
   node((2,1), [ p-3 ], name: <a4> , fill: actor),

   node(enclose: (<m2>, <a4>, <a3>), name: <c1> , align(bottom + right)[case 1],
     fill: gr, layer : -1 ),

   node((2,2), [ p-3 ], name: <a5> , fill: actor),
   node((3,2), [ p-2 ], name: <m3> , fill: msg),
   node((2,3), [ p-1 ], name: <m4> , fill: msg),

   node(enclose: (<a5>, <m3> , <m4>), name: <c2> , align(bottom + right)[case 2],
     fill: gr, layer : -1 ),

   node(enclose: (<c1>, <c2>),
     layer : -1 , stroke: dotted),

   edge-stroke: 0.12em + black.lighten(50%),

   edge(<m1> , "-->", <a3> , bend: 20% , layer : 0),
   edge(<m1> , "-->", <a4> , bend: -20% , layer : 0),
   edge(<m3> , "-->", <a1> , bend: 20% , layer : 0),
/*   edge(<po-wood> , "-->", <pos-wood> , bend: 10%, layer: 0, label:((body: "?" , side: bottom))),
   edge(<po-wood> , "-->", <pos-potatoes> , bend: +10%, layer: 0, label:((body: "?" , side: bottom))),
*/

    ),
 caption: [One interaction is possible in any of the two cases.]
) <mom-1>


As we we saw in @three-villages-2 , for a specific `&-Structure`, all we need is that an emitter is
guaranteed to be accepted by any of the reactors of the other system. Thus, we need a covering of
the predicate of an emitter by the reactors of the other system. The union (`⋁r∈`) of all reactors
is the maximum covering that we can build, thus this will be our condition.

#box-code()[
```agda
-- TODO It should be non-empty.
_has-covering-at_ : MType 𝓥 → &-Struct 𝓥' 𝓦 → _ ̇
_has-covering-at_ b &p
 = < b > ⇒ₚ < ⋁r∈ &p >

∃-emitter-at_covered-by_ : &-Struct 𝓥 𝓦 → &-Struct 𝓥' 𝓦' → 𝓤 ⊔ 𝓥 ⁺ ⊔ 𝓦 ⊔ 𝓥' ⁺ ⊔ 𝓦' ̇
∃-emitter-at a covered-by b = Σ em ꞉ emitter-in a , (< em > has-covering-at b) 
```
]

Of course, the other direction is also acceptable. Thus :

#box-code()[
```agda

&-One-interaction-is-possible : &-Struct 𝓥 𝓦 → &-Struct 𝓥' 𝓦' → 𝓤 ⊔ 𝓥 ⁺ ⊔ 𝓦 ⊔ 𝓥' ⁺ ⊔ 𝓦' ̇
&-One-interaction-is-possible a b = ∃-emitter-at a covered-by b + ∃-emitter-at b covered-by a

```
]

But a system can be in any number of `&-Structures` without us being able to figure out a priori
where it is. Thus we need to guarantee that an interaction is possible at any combination of
`&-Structures` of systems `a` and `b`.

#box-code()[
```agda

One-interaction-is-possible : Struct 𝓥 𝓦 𝓣 → Struct 𝓥' 𝓦' 𝓣' → 𝓤 ⊔ 𝓥 ⁺ ⊔ 𝓦 ⁺ ⊔ 𝓥' ⁺ ⊔ 𝓦' ⁺ ⊔ 𝓣 ⊔ 𝓣' ̇
One-interaction-is-possible a b
 = (&a : Σ < a >) → (&b : Σ < b > ) → &-One-interaction-is-possible < &a > < &b >

```
]


=== Structural Abstraction

We have now defined the condition for two systems to be momentarily coupled. We saw that this
depends on the structure of those systems. This is problematic, because any change inside one of the
systems might break coupling. What we want is to provide the minimum details about the internal
structure of the system, that at the same time guarantee interaction, so as to allow their separate
independent evolution as we described in @compLev .

Let us first define a `Substitution rule`:
#definition[

A system `a` can substitute a system `b`, if for any contex `ctx`, if `b` , `ctx` are coupled, then
`a` , `ctx` are coupled.

]

#box-code()[
```agda
_⊑&_ : &-Struct 𝓥 𝓦 → &-Struct 𝓥' 𝓦' → 𝓤ω 
pa ⊑& pb = ∀{𝓥' 𝓦'} → (ctx : &-Struct 𝓥' 𝓦')
   → &-One-interaction-is-possible pb ctx → &-One-interaction-is-possible pa ctx

_⊑_ : Struct 𝓥 𝓦 𝓣 → Struct 𝓥' 𝓦' 𝓣' → 𝓤ω 
pa ⊑ pb = ∀{𝓥' 𝓦' 𝓣'} → (ctx : Struct 𝓥' 𝓦' 𝓣')
   → One-interaction-is-possible pb ctx → One-interaction-is-possible pa ctx
```
]

Now that we have defined our goal, we need to find a relation between systems `a` and `b` that makes
`a` a substitute of `b`.  We do this by defining a partial order on structures.

#figure(
 diagram(
   spacing:2.3em,
   node-inset: 0.7em,     // padding around node body
   node-corner-radius: 0.7em,
   node-shape: rect,

   node((0,0), [ p-3 and p-4 ], name: <m1> , fill: msg),
   node((1,0), [... ], name: <a1> , fill: actor),
   node((0,1), [ ... ], name: <a2> , fill: actor),

   node(enclose: (<m1>, <a1> , <a2>),
     fill: bl , layer : -1 ),


   node((2,0), [ p-3 ], name: <m2> , fill: msg),
   node((3,0), [ ... ], name: <a3> , fill: actor),
   node((2,1), [ ... ], name: <a4> , fill: actor),

   node(enclose: (<m2>, <a4>, <a3>), name: <c1>,
     fill: gr, layer : -1 ),

   node((4,0), [ p-2 ], name: <a5> , fill: actor),
   node((5,0), [ p-1 ], name: <a6> , fill: actor),
   node((4,1), [ ... ], name: <m4> , fill: msg),

   node(enclose: (<a5>, <a6> , <m4>), name: <c2>,
     fill: ye, layer : -1 ),

   edge-stroke: 0.12em + black.lighten(50%),

   edge(<m1> , "o-o", <m2> , bend: 20% , layer : 0 ,stroke: 0.12em + red),
   edge(<m1> , "-->", <a5> , bend: 20% , layer : 0 , stroke: 0.12em + red.lighten(50%)),
   edge(<m1> , "-->", <a6> , bend: -20% , layer : 0 , stroke: 0.12em + red.lighten(50%)),
   edge(<m2> , "-->", <a5> , bend: 20% , layer : 0),
   edge(<m2> , "-->", <a6> , bend: -20% , layer : 0),
    ),
 caption: [example for @pr1]
) <mom-2>



#proposition[
if for an emitter `em-b` of &-structure `b`, `a` has a smaller emitter `em-a` , then if
the emitter `em-b` is guaranteed to interact with the `ctx`, so does `em-a`.
] <pr1>

Because of this, we define:

#box-code()[
```agda
∀-emitter-in_∃-a-smaller-in_ : &-Struct 𝓥 𝓦 → &-Struct 𝓥' 𝓦' → _
∀-emitter-in &b ∃-a-smaller-in &a = (bem : emitter-in &b) → Σ aem ꞉ emitter-in &a , < < aem > > ⇒ₚ < < bem > >
```
]

#figure(
 diagram(
   spacing:2.3em,
   node-inset: 0.7em,     // padding around node body
   node-corner-radius: 0.7em,
   node-shape: rect,

   node((0,0), [ p-3 ], name: <a10> , fill: actor),
   node((1,0), [ p-2 ], name: <a1> , fill: actor),
   node((0,1), [ p-4 or p-5 ], name: <a9> , fill: actor),

   node(enclose: (<a10>, <a1> , <a9>),
     fill: bl , layer : -1 ),


   node((2,0), [ ... ], name: <a2> , fill: actor),
   node((3,0), [ p-2 ], name: <a3> , fill: actor),
   node((2,1), [ p-3 or p-4 ], name: <a4> , fill: actor),

   node(enclose: (<a2>, <a4>, <a3>), name: <c1>,
     fill: gr, layer : -1 ),

   node((4,0), [ ... ], name: <a5> , fill: actor),
   node((5,0), [ ... ], name: <a6> , fill: actor),
   node((4,1), [ P-5 ], name: <m4> , fill: msg),

   node(enclose: (<a5>, <a6> , <m4>), name: <c2>,
     fill: ye, layer : -1 ),

   edge-stroke: 0.12em + black.lighten(50%),

   edge(<a1> , "o-o", <a3> , bend: 20% , layer : 0 ,stroke: 0.12em + red),
   edge(<a9> , "o-o", <a4> , bend: 10% , layer : 0 ,stroke: 0.12em + red),
   edge(<a10> , "o-o", <a4> , bend: 10% , layer : 0 ,stroke: 0.12em + red),
   edge(<a10> , "<--", <m4> , bend: 10% , layer : 0 ,stroke: 0.12em + red.lighten(50%)),
   edge(<a9> , "<--", <m4> , bend: 10% , layer : 0 ,stroke: 0.12em + red.lighten(50%)),
   edge(<a3> , "<--", <m4> , bend: 10% , layer : 0),
   edge(<a4> , "<--", <m4> , bend: 10% , layer : 0),
    ),
 caption: [example for @pr2]
) <mom-3>

#proposition[

if for every reactor `re-b` of &-structure `b` , `re-b` is covered by the reactors of `a`, then if an
emitter of the context is covered by the reactors of `re-b` , it will also be covered by the reactors
of `a`.

] <pr2>

#box-code()[
```agda

∀-reactor-in_∃-covering-in_ : &-Struct 𝓥 𝓦 → &-Struct 𝓥' 𝓦' → _
∀-reactor-in &b ∃-covering-in &a
 = (bre : reactor-in &b) → < bre > has-covering-at &a

```
]

#definition[

If both conditions of @pr1 and @pr2 hold, then we say that `a ≼& b` , a is less than b.

]

#proposition[

If `a ≼& b` , then a can substitute b, `a ⊑& b`.

]

#box-code()[
```agda

infix 2 _≼&_
_≼&_ : &-Struct 𝓥 𝓦 → &-Struct 𝓥' 𝓦' → _
&a ≼& &b = ∀-emitter-in &b ∃-a-smaller-in &a × (∀-reactor-in &b ∃-covering-in &a)

```
]

#definition[

If `&a ≼& &b` is true for all &a in a and &b in b, then we say that `a ≼ b` , a is less than b.

]

#proposition[

If `a ≼ b` , then a can substitute b, `a ⊑ b`.

]

#box-code()[
```agda

infix 2 _≼_
_≼_ : Struct 𝓥 𝓦 𝓣 → Struct 𝓥' 𝓦' 𝓣' → _
a ≼ b = (&a : Σ < a >) → Σ &b ꞉ Σ < b >  , < &a > ≼& < &b >

```
]

#box-ref-code()[
```
≼&→⊑& : (&a : &-Struct 𝓥 𝓦) → (&b : &-Struct 𝓥' 𝓦') → &a ≼& &b → &a ⊑& &b

≼→⊑ : (a : Struct 𝓥 𝓦 𝓣) → (b : Struct 𝓥' 𝓦' 𝓣') → a ≼ b → a ⊑ b
```
]

The proofs can be found in @mom-proofs.

=== Structural Complement

There are cases where we do not know the structure of the system we are replacing. We might only
know the context. What structural properties should our system have in order to momentarily interact
with that specific context?

We know from the previous section that if `a ≼ b` and `b` is coupled with `c`, then `a` is coupled
with `c`. Thus, all we need to find is the greatest `b` that is coupled with `c`. It shouldn't have
any elements that do not contribute in the interaction with c, and the elements that it has should
impose the least amount of _constrain_ on the structure.

#box-code()[

```agda

_ᶜ : EType 𝓥 → EType 𝓥
(a , is-reacting) ᶜ = a , is-emitting
(a , is-emitting) ᶜ = a , is-reacting

&-⋁r∈_ : &-Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺) → &-Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺)
&-⋁r∈_ &pa
 = (λ { (v , is-reacting) → < v > ⇔ₚ < ⋁r∈ &pa >
      ; (v , is-emitting) → < &pa > (v , is-emitting)}) , ⋆


s⋁r∈_ : Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺) (𝓤 ⁺ ⊔ 𝓥 ⁺⁺) → Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺) (𝓤 ⁺ ⊔ 𝓥 ⁺⁺)
s⋁r∈_ a = (λ &v → Σ &a ꞉ Σ < a > , < &v > ⇔ₚ < &-⋁r∈ < &a > >) , ⋆

```

]

/*
```agda


-- -- -- a choice function
-- -- -- it picks one BSet from each &PSet that belongs in PSet
-- -- Fun : <PSet> 𝓥 𝓦 𝓣 → _ ̇
-- -- Fun {𝓥 = 𝓥} {𝓦 = 𝓦} a
-- --  = (&a : Σ a) → Σ < < &a > >

-- -- F⇒&P : {a : <PSet> 𝓥 (𝓤 ⊔ 𝓥 ⁺) (𝓤 ⁺ ⊔ 𝓥 ⁺⁺)} → Fun a
-- --        → (EType 𝓥) Pred (𝓤 ⁺ ⊔ 𝓥 ⁺⁺)
-- -- F⇒&P {a = a} f o = Σ &a ꞉ Σ a , < f &a > ＝₂ (o ᶜ)

-- -- _ᵀ : <PSet> 𝓥 (𝓤 ⊔ 𝓥 ⁺) (𝓤 ⁺ ⊔ 𝓥 ⁺⁺) → <PSet> 𝓥 (𝓤 ⊔ 𝓥 ⁺) (𝓤 ⁺ ⊔ 𝓥 ⁺⁺)
-- -- (a ᵀ) o =  let a→← = a→←a a in Σ f ꞉ Fun a→← , F⇒&P f ⇔ₚ < o >

-- -- a-aᵗ-red : (a : <PSet> 𝓥 (𝓤 ⊔ 𝓥 ⁺) (𝓤 ⁺ ⊔ 𝓥 ⁺⁺)) → PSet-PSet-reducible a (a ᵀ)
-- -- a-aᵗ-red a Σ&a@(&a , &a∈a) Σ&aᵗ@(&aᵗ , &aᵗ∈aᵗ@(f , exeq))
-- -- -- Goal: &PSet-reducible <&a> <&aᵗ>
-- -- -- ————————————————————————————————————————————————————————————
-- -- -- Σ&aᵗ      : Σ (a ᵀ)
-- -- -- Σ&a       : Σ a
-- -- -- f         : Fun (a→←a a)
-- -- -- exeq      : F⇒&P f ⇔ₚ < &aᵗ >
-- --  = Case bs-picked-from-&a→← of
-- --     λ { (bs2@(bs , ₀) , bs∈&a→←a) eq →
-- --           inl
-- --    -- &PSet-reducible→ (<&a>) (<&aᵗ>)
-- --           (((bs , bs∈&a→←a) ,
-- --    -- msg-reducible <bs> <&aᵗ> 
-- --         λ m m∈bs →
-- --    --  aΣ <&aᵗ>
-- --           (bs , exeq .pr₁ (bs , ₁) (Σ&a→← , ((ap (λ z → z .pr₁ .pr₂) eq) , ＝→⇐⇒ₚ _ _ (ap (λ z → z .pr₁ .pr₁ .pr₁) (eq ⁻¹))))) , m∈bs))
-- --       ; ((bs , ₁) , bs∈&a→←) eq →
-- --          inr
-- --    -- &PSet-reducible→ (&aᵗ .pr₁) (&a .pr₁)
-- --       ((bs , exeq .pr₁ (bs , ₀) (Σ&a→← , (((ap (λ z → z .pr₁ .pr₂) eq) , ＝→⇐⇒ₚ _ _ (ap (λ z → z .pr₁ .pr₁ .pr₁) (eq ⁻¹)))))) ,
-- --   -- msg-reducible (bs .pr₁) (&a .pr₁)
-- --       λ m m∈bs → bs∈&a→← .pr₁ m m∈bs)
-- --       } where
-- --  open Pred₂'
-- --  &a→← = a→←a-& < &a >
-- --  &a→←∈a→← : a→←a a (&a→← , ⋆)
-- --  &a→←∈a→← = Σ&a , ((λ v z → z) , (λ v z → z))
-- --  Σ&a→← = (&a→← , ⋆) , &a→←∈a→←
-- --  bs-picked-from-&a→← = f Σ&a→←
-- --  bs-with-eq : Σ (λ x → x ＝ f Σ&a→←)
-- --  bs-with-eq = bs-picked-from-&a→← , refl

-- -- -- We need to construct a BSet in the same universe.
-- -- Cond : (a : <PSet> 𝓥 (𝓤 ⊔ 𝓥 ⁺) 𝓣) → 𝓤 ⁺ ⊔ 𝓥 ⁺⁺ ⊔ 𝓣 ̇
-- -- Cond {𝓥 = 𝓥} a = ∀ (&a : Σ a) → Σ v ꞉ BSet 𝓥 , < v > ⇔ₚ λaΣ < < &a > >

-- -- Condf : (a : <PSet> 𝓥 (𝓤 ⊔ 𝓥 ⁺) (𝓤 ⁺ ⊔ 𝓥 ⁺⁺)) → _
-- -- Condf {𝓥 = 𝓥} a = (f : Fun a) → Σ p ꞉ &PSet 𝓥 (𝓤 ⊔ 𝓥 ⁺) , F⇒&P f ⇔ₚ < p >

-- -- cb-red⇒c≼bᵀ : (a b : <PSet> 𝓥 (𝓤 ⊔ 𝓥 ⁺) (𝓤 ⁺ ⊔ 𝓥 ⁺⁺)) → Cond a → Condf (a→←a a) → PSet-PSet-reducible a b → b ≼ (a ᵀ)
-- -- cb-red⇒c≼bᵀ {𝓥 = 𝓥} a b cond condf red-a-b &b = &aᵀ , d , d2 where
-- --  a→← = a→←a a
-- --  G : (&a→← : Σ a→←) → (k : (Σ < < &a→← > >)) → 𝓤 ⊔ 𝓥 ⁺ ̇
-- --  G &a→← ((e , ₁) , v) = Σ bs ꞉ mΣ < < &b > > , msg-reducible < < bs > > < < < &a→← .pr₂ > > >
-- --  G &a→← ((e , ₀) , v) = msg-reducible < e > < < &b > >
-- --  f : (&a→← : Σ a→←) → Σ (G &a→←)
-- --  f &a→← = l2 l1 where
-- --   &v = < &a→← >
-- --   &a = < &a→← .pr₂ >
-- --   &v⇔ₚa→←a-&a = &a→← .pr₂ .pr₂
-- --   l1 : &PSet-reducible < < &a > > < < &b > >
-- --   l1 = red-a-b &a &b
-- --   l2 : &PSet-reducible < < &a > > < < &b > > → _
-- --   l2 (inl (mΣ&a@(bs , bs₀∈&a) , ms-red)) = ((bs , ₀) , &v⇔ₚa→←a-&a .pr₂ _ bs₀∈&a) , ms-red
-- --   l2 (inr (mΣ&b@(bs , bs₀∈&b) , ms-red)) = ((cond &a .pr₁ , ₁) ,  &v⇔ₚa→←a-&a .pr₂ _ h) , ((bs , bs₀∈&b) , ms-red) where
-- --    h : a→←a-& < < &a > > (cond &a .pr₁ , ₁ )
-- --    h = cond &a .pr₂
-- --  &aᵀ : Σ (a ᵀ)
-- --  &aᵀ = condf (λ &a→← → f &a→← .pr₁) .pr₁ , (λ &a→← → f &a→← .pr₁) , condf (λ &a→← → f &a→← .pr₁) .pr₂ 
-- --  d : (bsa : mΣ < < &aᵀ > >) →
-- --       Σ bsb ꞉ mΣ < < &b > > , < < bsb > > ⇒ₚ < < bsa > >
-- --  d q@(bs , bs₀∈p) = h where
-- --  -- I used "F⇒&P f ⇔ₚ < o >" to get that
-- --   <f> = (λ &a→← → f &a→← .pr₁)
-- --   bs₀∈F⇒&Pf : F⇒&P <f> (bs , ₀)
-- --   bs₀∈F⇒&Pf = condf (λ &a→← → f &a→← .pr₁) .pr₂ .pr₂ (bs , ₀) bs₀∈p
-- --   <f>V : Σ (a→←a a)
-- --   <f>V = bs₀∈F⇒&Pf .pr₁
-- --   V = < <f>V >
-- --   V∈a→←a-a : a→←a a V
-- --   V∈a→←a-a = <f>V .pr₂
-- --   Σ&a = V∈a→←a-a .pr₁
-- --   V⇔ₚa→←a-&-&a : < V > ⇔ₚ a→←a-& < < Σ&a > >
-- --   V⇔ₚa→←a-&-&a = V∈a→←a-a .pr₂
-- --   k = < <f> <f>V >
-- --   k∈V : < V > k
-- --   k∈V = <f> <f>V .pr₂
-- --   <fV⇒>=bs₁ : k ＝₂ (bs , ₁) 
-- --   <fV⇒>=bs₁ = bs₀∈F⇒&Pf .pr₂
-- --   l : ∀ k → k ＝ < <f> <f>V > → (k∈V : < V > k) → k ＝₂ (bs , ₁) → G <f>V (k , k∈V) → Sigma (mΣ < < &b > >) (λ bsb → < < bsb > > ⇒ₚ < < q > >)
-- --   l (k , ₁) eq k∈V (refl , eq2) (bmΣ , g) = bmΣ , we where
-- --    we : < < bmΣ > > ⇒ₚ < bs >
-- --    we msg ww = eq2 .pr₂ msg (l2 .pr₂ msg l1) where
-- --     l1 : λaΣ < < Σ&a > > msg
-- --     l1 = g msg ww
-- --     vλ : _
-- --     vλ = cond Σ&a .pr₁
-- --     msg∈vλ = cond Σ&a .pr₂ .pr₂ msg l1
-- --     l2 : < k > ⇔ₚ λaΣ < < Σ&a > >
-- --     l2 = V⇔ₚa→←a-&-&a .pr₁ (k , ₁) k∈V
   
-- --   h = l k refl k∈V <fV⇒>=bs₁ (f <f>V .pr₂)
-- --  d2 : (bsa : aΣ < < &aᵀ > >) → msg-reducible < < bsa > > < < &b > >
-- --  d2 q@(bs , bs₁∈p) = h where
-- --   <f> = (λ &a→← → f &a→← .pr₁)
-- --   bs₀∈F⇒&Pf : F⇒&P <f> (bs , ₁)
-- --   bs₀∈F⇒&Pf = condf (λ &a→← → f &a→← .pr₁) .pr₂ .pr₂ (bs , ₁) bs₁∈p
-- --   <f>V : Σ (a→←a a)
-- --   <f>V = bs₀∈F⇒&Pf .pr₁
-- --   V = < <f>V >
-- --   V∈a→←a-a : a→←a a V
-- --   V∈a→←a-a = <f>V .pr₂
-- --   Σ&a = V∈a→←a-a .pr₁
-- --   V⇔ₚa→←a-&-&a : < V > ⇔ₚ a→←a-& < < Σ&a > >
-- --   V⇔ₚa→←a-&-&a = V∈a→←a-a .pr₂
-- --   k = < <f> <f>V >
-- --   k∈V : < V > k
-- --   k∈V = <f> <f>V .pr₂
-- --   <fV⇒>=bs₁ : k ＝₂ (bs , ₀) 
-- --   <fV⇒>=bs₁ = bs₀∈F⇒&Pf .pr₂
-- --   l : ∀ k → k ＝ < <f> <f>V > → (k∈V : < V > k) → k ＝₂ (bs , ₀) → G <f>V (k , k∈V) → msg-reducible < < q > > < < &b > >
-- --   l (k , ₀) eq k∈V (refl , eq2) g = we where
-- --    we : (msg : S×Msg) → < bs > msg → λaΣ < < &b > > msg
-- --    we = λ msg z → g msg (eq2 .pr₁ msg z)

-- --   h = l k refl k∈V <fV⇒>=bs₁ (f <f>V .pr₂)

-- ```


-- -- /*


-- -- #figure(
-- --  diagram(
-- --   spacing: (1cm, 4mm), // column and row gutter
-- --   node-inset: 8pt,     // padding around node body
-- --   node-fill: teal.mix(fuchsia),
-- --   edge-stroke: 2pt + gray,
-- --   node((0,0))[A], edge(), node((1,0))[B],
-- --   node((2,1))[C], node((2,-1), fill: orange)[D],
-- --   edge((1,0), (2,1), bend: 45deg),
-- --   edge((1,0), "=>", (2,-1), stroke: 1pt + black),
-- --  ),
-- -- caption: [Hello]
-- -- )


-- -- #diagram(
-- --   spacing: 4pt,
-- --   node-stroke: 1pt,
-- --   node-fill: white,
-- --   node-corner-radius: 2pt,
-- --   node((0,0), [Sight], name: <sight>),
-- --   node((1,0), [Sound]),
-- --   node((2,0), [Smell], name: <smell>),
-- --   node((0,1), [Senses], colspan: 3),
-- --   node((0,0), rowspan: 2, colspan: 3,
-- --     fill: yellow, extrude: 4pt, layer: -1),
-- -- )


-- -- */
