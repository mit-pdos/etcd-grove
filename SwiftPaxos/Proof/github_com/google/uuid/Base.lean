/-
The package fact of `github.com/google/uuid` (v1.3.1, translated from its real code since 2026-12-02,
Perennial's crypto/rand plan §9): `rander` holds the default reader, `crypto/rand.Reader`'s value
(`crypto.internal.rand.defaultReader`), and `poolEnabled` holds `false`, both for good: their
initializers write them (`rander = rand.Reader`, `poolEnabled = false`) and only the untranslated
`SetRand`, `EnableRandPool` and `DisableRandPool` write them after, so no verified program does (a
program that calls them is outside the specs, as one assigning `crypto/rand.Reader` is outside
Perennial's). So `NewRandom` reads 16 bytes from the default reader, which fills them and returns no
error (`crypto.internal.rand.wp_defaultReader_readerOk`), and never takes the pool's branch. (Until
2026-12-02 uuid was translated from its model, models/uuid, `NewRandom` over goose's
`primitive.RandomUint64`, its fact `True`; until dsv-retire-2, 2026-11-25, names only.)
-/
module

public import SwiftPaxos.GeneratedProof.github_com.google.uuid
public import Perennial.Proof.encoding.binary.Base
public import Perennial.Proof.crypto.rand.Base
public import Perennial.Proof.io.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.time.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI

/-- Slicing an array through a pointer, `Slice (ArrayType n t)`, as a step tagged `under`, so that
`go.slice_underlying` gives the step of slicing a **named** array type (`uuid[0:4]` on a `UUID`, a
`[16]byte`: `ID`, `NewRandom`). A theorem, not an assumption: the tag is only a label for instance
search, and the step is Perennial's `go.slice_array_step`. Perennial states that step untagged
(where `go.index_ref_array` is tagged `under`), so no named array can be sliced there: the general fix,
tagging it, is in `notes/perennial-changes.md` (2026-11-25). -/
instance slice_array_step_under [GooseExts] [GoLocalContext] [GoGlobalContext]
    [GoSemanticsFunctions] [go.PreSemantics] (n : Int) (elem_type : go.GoType) (p : Loc)
    (low high : w64) {V : Type} {zv : ZeroVal V} [TypeRepr elem_type V] :
    ⟦Slice (go.ArrayType n elem_type), (#p, #low, #high)⟧ ⤳[under]
       (if 0 ≤ sint.Z low ∧ sint.Z low ≤ sint.Z high ∧ sint.Z high ≤ n then
          #(slice.mk (arrayIndexRef V (sint.Z low) p) (high - low) (W64 n - low))
        else Panic "slice bounds out of range") :=
  ⟨go.slice_array_step n elem_type p low high⟩

namespace github_com.google.uuid

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The package-initialized state (the file header): `rander` holds the default reader and
`poolEnabled` `false`, for good. -/
abbrev isInitialized : IProp GF :=
  iprop(globalAddr rander ↦□ crypto.internal.rand.defaultReader ∗ globalAddr poolEnabled ↦□ false)

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.google.uuid :=
  define_is_pkg_init
    iprop(globalAddr rander ↦□ crypto.internal.rand.defaultReader ∗ globalAddr poolEnabled ↦□ false)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.github_com.google.uuid :=
  build_get_is_pkg_init_wf

theorem isInitialized_access :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.google.uuid ⊢ isInitialized (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.github_com.google.uuid

end def_

end github_com.google.uuid
end Perennial
