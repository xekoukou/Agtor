#import "common.typ": *
#import "@preview/ilm:3.0.0": *

#show: marginalia.setup.with(
inner: ( far: 5mm, width: 0mm, sep: 10mm ),
outer: ( far: 5mm, width: 50mm, sep: 5mm ),
// top: 2.5cm,
// bottom: 2.5cm,
book: false,
// clearance: 12pt,
)

#show: init-color-my-agda

#show: thmbox-init()


#set par(
  first-line-indent: 1em,
  justify: true,
)

#show: ilm.with(
  title: text(fill: olive)[Ryaki],
  authors: "Αποστόλης Ξεκουκουλωτάκης" ,
  date: none
)

#show raw: set text(font: "DejaVu Sans Mono")
#show raw.where(block: true): set text(size: 0.9em)
#show figure: set text(size: 0.7em)

#set heading(numbering: "I.1.a.1")

#cover-page()

#outline()

= Theory
#include "Introduction.typ"
#include "TheoryAndPractice.typ"
#include "InformalModel.typ"
#include "CompositionLevels.typ"
#include "DemocracyCost.typ"
#include "Variation.typ"
#include "Revolution.typ"

= Specification Language
  #include "Preface.typ"
  #include "Spec-Introduction.lagda.typ"
    #include "Msg.lagda.typ"
    #include "Msg-Pred.lagda.typ"
    #include "&-Structure.lagda.typ"
    #include "Structure.lagda.typ"
  #include "Mom-Struct-Coupling.lagda.typ"
    #include "Structural-Abstraction.lagda.typ"
    #include "Structural-Complement.lagda.typ"
  #include "Structural-Coupling.lagda.typ"

#show: appendix

= Properties and General Definitions

#set heading(offset: 1)
#include "Some-Definitions.lagda.typ"
#include "PredP.lagda.typ"
#include "Msg-Pred-properties.lagda.typ"
#include "&-Structure-properties.lagda.typ"
#include "Structure-properties.lagda.typ"
#set heading(offset: 0)
#include "Mom-Struct-Coupling-properties.lagda.typ"

#list-of-figures()
#bibliography("bibliography.bib")