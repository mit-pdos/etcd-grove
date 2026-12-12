/- Lean-first (no Rocq counterpart).

The proof of `closest_preceeding_vnode.spec`: the two distances in a common width, compared with `bytes.Compare`.
-/
module

public import Chord.Spec.github_com.armon.go_chord.closest_preceeding_vnode
public import Chord.Spec.github_com.armon.go_chord.distanceWidth
public import Chord.Spec.github_com.armon.go_chord.distance
public import Perennial.Spec.bytes.Compare
import all Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem closest_preceeding_vnode.wp_proof
    (wp_width : distanceWidth.spec (GF := GF) (hG := hG))
    (wp_distance : distance.spec (GF := GF) (hG := hG))
    (wp_Compare : bytes.Compare.spec (GF := GF) (hG := hG)) :
    closest_preceeding_vnode.spec (GF := GF) (hG := hG) := by
  intro ok a b key kb dk bits
  wp_start as ⟨#Ha, #Hb, Hkey⟩
  ihave #Hbytes : isPkgInit (PROP := IProp GF) pkg_id.bytes $$ []
  · iPkgInit
  ihave #Ha' := Ha
  iunfold vnodePtr at Ha'
  icases Ha' with ⟨%av, %aid, -, #Hav, #Haid, -⟩
  ihave #Hb' := Hb
  iunfold vnodePtr at Hb'
  icases Hb' with ⟨%bv, %bid, -, #Hbv, #Hbid, -⟩
  ihave %Hal := ownSlice_len $$ Haid
  ihave %Hbl := ownSlice_len $$ Hbid
  ihave %Hkl := ownSlice_len $$ Hkey
  iStructNamed Hav
  iStructNamed Hbv
  (try wp_auto)
  wp_apply (wp_width av.Id' key bits) as %w1 %Hw1
  · ipureintro; exact ⟨Hal.2, Hkl.2⟩
  (try wp_auto)
  wp_apply (wp_width bv.Id' key bits) as %w2 %Hw2
  · ipureintro; exact ⟨Hbl.2, Hkl.2⟩
  (try wp_auto)
  wp_if_destruct
  all_goals
    (try wp_auto)
    wp_apply (wp_distance av.Id' key aid kb DFrac.discard dk bits _) $$ [Hkey] as %da ⟨-, Hkey, %das, Hda⟩
    · iframe Haid Hkey; ipureintro; word
    (try wp_auto)
    wp_apply (wp_distance bv.Id' key bid kb DFrac.discard dk bits _) $$ [Hkey] as %db ⟨-, Hkey, %dbs, Hdb⟩
    · iframe Hbid Hkey; ipureintro; word
    (try wp_auto)
    wp_apply wp_Compare da db (DFrac.own 1) (DFrac.own 1) das dbs $$ [Hda Hdb] as ⟨-, -⟩
    · iframe Hda Hdb
    (try wp_auto)
    wp_if_destruct
    all_goals
      (try wp_auto)
      iapply HΦ
      iframe Hkey
      ipureintro
      simp

end proof

end github_com.armon.go_chord

end Perennial
