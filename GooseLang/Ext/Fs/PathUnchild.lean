/-
A path's spine taken apart at its last component (`osPathS_unchild`, the converse of `osPathS_child`): a spine to
`child d b` and a spine to `d` give back the whole spine to `d` and the claim's fraction on `b`. The instance-free
home of `os.osPathS_unchild` (`Proof/os/MkdirAllParts.lean`, over `go.Semantics`/`os.Assumptions`) and of the WAL's
copy `nc_osPathS_unchild` (`NameClaims.lean`), verbatim but for the names: what bootstrapSnapshot's `.lent` arm needs
to return the member claim whole after building the snapshot directory's spine out of it (hNS H7 N2 B2-lent,
2026-12-09). In a module of its own, beside `PathAgree`, so that adding it rebuilds nothing else. Untrusted.
-/
module

public import GooseLang.Ext.Fs.PathAgree

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProofMode

section unchild
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]

/-- A spine ends with its last component's claim. -/
theorem osSpine_unsnoc (cs : List GoString) (c : GoString) (j0 : Ino) (dq : DFrac) (J : Ino) :
    osSpine (L := L) j0 (cs ++ [c]) dq J ⊢ ∃ (j : Ino) (h : NamesH), osSpine j0 cs dq j ∗
      osNames j (.only [c]) dq h ∗ ⌜h.cur !! c = some (.dir J)⌝ := by
  induction cs generalizing j0 with
  | nil =>
    rw [List.nil_append, osSpine_cons]
    iintro ⟨%h, %J', Hn, %hJ, Hs⟩
    isimp only [osSpine_nil] at Hs
    icases Hs with %he
    subst he
    iexists j0, h
    rw [osSpine_nil]
    iframe
    isplitl [] <;> ipureintro
    · rfl
    · exact hJ
  | cons x cs ih =>
    rw [List.cons_append, osSpine_cons]
    iintro ⟨%h, %J', Hn, %hJ, Hs⟩
    icases ih J' $$ Hs with ⟨%j, %h', Hs, Hn', %hc⟩
    iexists j, h'
    rw [osSpine_cons]
    iframe
    isplitl [] <;> ipureintro
    · exact hJ
    · exact hc

/-- A spine to `d/b` and a spine to `d` give back a whole spine to `d` and the claim on `b`. -/
theorem osPathS_unchild (R : Roots) (d b : GoString) (j J : Ino) (e a : Qp) (hb : NameOk b) :
    osPathS (L := L) R (child d b) (DFrac.own e) J ∗ osPathS R d (DFrac.own a) j ⊢
      ∃ h, osPathS R d (DFrac.own (e + a)) j ∗ osNames j (.only [b]) (DFrac.own e) h ∗
        ⌜h.cur !! b = some (.dir J)⌝ := by
  unfold osPathS
  iintro ⟨⟨%r, %j0, %cs, %hp, Hs⟩, ⟨%r', %j0', %cs', %hp', Hs'⟩⟩
  obtain ⟨hR, hm, hcs, he⟩ := hp
  obtain ⟨-, hm', hcs', rfl⟩ := hp'
  rw [← joinPath_snoc] at he
  have hcsb : ∀ x ∈ cs' ++ [b], NameOk x := by
    intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hcs' x hx
    · exact hb
  obtain ⟨hrj, rfl⟩ := root_split_unique hR hm' hm hcsb hcs he
  simp only [Prod.mk.injEq] at hrj
  obtain ⟨rfl, rfl⟩ := hrj
  icases osSpine_unsnoc cs' b j0' (DFrac.own e) J $$ Hs with ⟨%j'', %h, Hs, Hn, %hJ⟩
  icases osSpine_join cs' j0' e a j'' j $$ [Hs Hs'] with ⟨%hj, Hs⟩
  · isplitl [Hs]; iexact Hs; iexact Hs'
  subst hj
  iexists h
  isplitl [Hs]
  · iexists _, _, cs'
    iframe
    ipureintro; exact ⟨hR, hm', hcs', rfl⟩
  iframe
  ipureintro; exact hJ

end unchild

end Fs
end Perennial
