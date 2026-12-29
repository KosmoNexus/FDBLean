import FDBLean.Base

/-!
# FDBLean.Traits

The three binary chemical traits of the four canonical RNA bases, each
given by its own lookup table. These tables are restricted to `Base`;
modified bases are represented separately in `PhysicalEditing`.

* `R`, ring class: purine (`A`, `G`) is `0`, pyrimidine (`C`, `U`) is `1`.
* `S`, canonical Watson–Crick reference-pair contact class: weak, two
  contacts (`A`, `U`) is `0`; strong, three (`G`, `C`) is `1`.
* `M`, amino/keto class of the pairing face: amino (`A`, `C`) is `0`,
  keto (`G`, `U`) is `1`.

This module imports only the alphabet. It does not import the base
relations, the Klein group, or any other trait-dependent module, and no
table here is defined from another. The identity `M = R XOR S` and every
relation between a trait and a base relation are therefore theorems, proved
in `FDBLean.Profiles` and `FDBLean.ForcedAlphabet`.

Which class is called `0` is a naming choice. Renaming the two classes of a
trait changes no statement about the partition.
-/

namespace FDBLean

open Base

/--
Ring class. Purines `A`, `G` are `false`; pyrimidines `C`, `U` are `true`.
-/
def rBit : Base → Bool
  | A => false
  | G => false
  | C => true
  | U => true

/--
Canonical Watson–Crick reference-pair class. Two-contact pairs involving
`A`, `U` are `false`; three-contact pairs involving `G`, `C` are `true`.
-/
def sBit : Base → Bool
  | A => false
  | U => false
  | G => true
  | C => true

/--
Amino/keto class. Amino bases `A`, `C` are `false`; keto bases `G`, `U` are
`true`. This table is written independently; it is not defined as
`R XOR S`.
-/
def mBit : Base → Bool
  | A => false
  | C => false
  | G => true
  | U => true

end FDBLean
