/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/walpb/Snapshot__PbModelAppend.lean`: each set
`Index`/`Term` appends its tag and varint; a set conf state (raft's `csPtsCC` at `DFrac.discard`,
`walCsRoC_csPtsCC`) its tag, its `PbModelSize(cached)`'s varint, then its encoding (raft's
`ConfState.PbModelAppend`), checked against that size (exact uncached, and cached with the snapshot's witness, which holds the
conf state's: no mismatch); then the
unknown fields (frozen beside `snapHidden`'s invariant). The result is `snapEnc c` (`snapEnc_unfold`). As
raft's `SnapshotMetadata`'s.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__PbModelAppend
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelSize
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3
open WalEnc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 4000000 in
theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_SizeCS : raftpb.ConfState.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AppendCS : raftpb.ConfState.PbModelAppend.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l c b bs cached fr hsz
  rcases c with ⟨ix, tm, cs, u⟩
  wp_start as ⟨Hm, Hfr, Hb, Hcap⟩
  ihave ⟨-, HfrC⟩ := snapFresh_split l _ fr $$ Hfr
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hk := sliceKeep_refl (V := w8) b Hwf
  iunfold walSnapRoC at Hm
  icases Hm with ⟨%pi, %pt, %pc, %Hl, #HI, #HIc, #HT, #HTc, #HC, #Hc, #Hpb⟩
  iunfold snapHidden at Hpb
  iunfold pbMsg at Hpb
  icases Hpb with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
  rw [walSnapSize_eq] at hsz
  try simp only at hsz
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- `Index`, `Term`
  all_goals rcases ix with _ | i
  all_goals ihave #HIc' := HIc
  all_goals (try (iunfold recCell at HIc'; simp only))
  all_goals first
    | (icases HIc' with %Hpi; subst Hpi; wp_auto)
    | (ihave %Hpi := typedPointsto_not_null pi _ _ $$ HIc'
       simp only [decide_eq_false Hpi, Bool.not_false]
       wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk1])
  all_goals rcases tm with _ | t
  all_goals ihave #HTc' := HTc
  all_goals (try (iunfold recCell at HTc'; simp only))
  all_goals first
    | (icases HTc' with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc'
       simp only [decide_eq_false Hpt, Bool.not_false]
       wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b6 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b6 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b7 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1])
  -- the conf state
  all_goals rcases cs with _ | w
  all_goals (iunfold walCsOptRoC at Hc; try simp only)
  all_goals first
    | (icases Hc with %Hpc; subst Hpc; wp_auto)
    | (ihave Hcc := walCsRoC_csPtsCC pc w $$ Hc
       ihave %Hpc := csPtsCC_ne_null _ _ _ _ $$ Hcc
       simp only [decide_eq_false Hpc, Bool.not_false]
       wp_auto
       ihave HfrW := snapCsFresh_child l _ fr w pc rfl $$ HC HfrC
       wp_apply (wp_SizeCS pc _ w.toCSC _ _ fr) $$ [$Hcc $HfrW] as %k ⟨Hcc, %Hkk, -⟩
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       wp_apply (wp_AppendCS pc _ w.toCSC _ b2 _ _) $$ [$Hcc $Hb $Hcap] as %b3 ⟨-, Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlb : sint.Z b2.len + (csEncC w.toCSC).length = sint.Z b3.len := by
         obtain ⟨h2, h2'⟩ := Hb2l
         obtain ⟨h3, h3'⟩ := Hb3l
         simp only [List.length_append] at h2 h3
         have e2 : ((sint.nat b2.len : Nat) : Int) = sint.Z b2.len := Int.toNat_of_nonneg h2'
         have e3 : ((sint.nat b3.len : Nat) : Int) = sint.Z b3.len := Int.toNat_of_nonneg h3'
         omega
       by_cases hm : b3.len - b2.len = k
       rotate_left
       · -- a mismatch: only cached
         simp only [hm, _root_.decide_false, Bool.not_false]
         wp_auto
         wp_alloc er as Her
         wp_auto
         iapply HΦ
         iright
         ipureintro
         refine ⟨?_, ?_, by simp [interface.mkOk]⟩
         all_goals cases cached <;> cases fr
         all_goals first
           | rfl
           | (exfalso
              have hk := Hkk (by simp) (by simp only [WalSnapC.csC, Option.map, lenSize] at hsz; omega)
              exact hm (lenCheck_ne b3.len b2.len k _ hlb Hb2l.2 (by rw [csEncC_length]; exact hk)))
       have huk := lenCheck b3.len b2.len k _ hlb Hb2l.2 hm
       simp only [hm, _root_.decide_true, Bool.not_true]
       wp_auto
       rw [huk])
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b9 ⟨Hb, Hcap, -, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b9 Hwf.1 $$ [$Hk $Hk1]
    iapply HΦ
    ileft
    rw [snapEnc_unfold]
    simp only [WalSnapC.csC, Option.map, Wire.tag, List.append_assoc, List.append_nil]
    iframe

set_option maxHeartbeats 4000000 in
/-- **On an owned snapshot, its conf state pointer pinned** (`specOwnedAt`, 2026-12-12, pinsnap; until then
`specOwned`'s proof, pbfrac): the frozen proof's fields; the conf state's
size and encoding by raft's `ConfState.PbModelSize.specOwned` and `ConfState.PbModelAppend.specOwned`, its
size exact (uncached recomputed, cached fresh), so never a mismatch. -/
theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelAppend.wp_proofOwnedAt
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_SizeCS : raftpb.ConfState.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_AppendCS : raftpb.ConfState.PbModelAppend.specOwned (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelAppend.specOwnedAt (GF := GF) (hG := hG) := by
  intro l c sc csc pc b bs cached hsz
  rcases c with ⟨ix, tm, cs, u⟩
  have hcs : ∀ w, cs = some w → csSize w.toCSC < 2 ^ 63 := fun w hw =>
    Nat.lt_of_le_of_lt (walSnapSize_cs_le _ w hw) hsz
  wp_start as ⟨Hm, %Hf, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hk := sliceKeep_refl (V := w8) b Hwf
  iunfold snapOwnPin at Hm
  icases Hm with ⟨%st, %pi, %pt, %us, %Hl, Hst, HI, #HIc, HT, #HTc, HC, Hc, HU, HUs, Hsc, %Huf⟩
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- `Index`, `Term`
  all_goals rcases ix with _ | i
  all_goals ihave #HIc' := HIc
  all_goals (try (iunfold recCell at HIc'; simp only))
  all_goals first
    | (icases HIc' with %Hpi; subst Hpi; wp_auto)
    | (ihave %Hpi := typedPointsto_not_null pi _ _ $$ HIc'
       simp only [decide_eq_false Hpi, Bool.not_false]
       wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk1])
  all_goals rcases tm with _ | t
  all_goals ihave #HTc' := HTc
  all_goals (try (iunfold recCell at HTc'; simp only))
  all_goals first
    | (icases HTc' with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc'
       simp only [decide_eq_false Hpt, Bool.not_false]
       wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b6 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b6 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b7 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1])
  -- the conf state
  all_goals rcases cs with _ | w
  all_goals (iunfold walCsOwnOpt at Hc; try simp only)
  all_goals first
    | (icases Hc with %Hpc; subst Hpc; wp_auto)
    | (ihave %Hpc := csOwnP_ne _ _ _ $$ Hc
       simp only [decide_eq_false Hpc, Bool.not_false]
       wp_auto
       wp_apply (wp_SizeCS pc w.toCSC csc _) $$ [$Hc] as %k ⟨%csc', Hc, %Hkk⟩
       · ipureintro; intro h; exact (Hf h).2 w rfl
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       wp_apply (wp_AppendCS pc w.toCSC csc' b2 _ _) $$ [$Hc $Hb $Hcap] as %b3 ⟨Hc, Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlb : sint.Z b2.len + (csEncC w.toCSC).length = sint.Z b3.len := by
         obtain ⟨h2, h2'⟩ := Hb2l
         obtain ⟨h3, h3'⟩ := Hb3l
         simp only [List.length_append] at h2 h3
         have e2 : ((sint.nat b2.len : Nat) : Int) = sint.Z b2.len := Int.toNat_of_nonneg h2'
         have e3 : ((sint.nat b3.len : Nat) : Int) = sint.Z b3.len := Int.toNat_of_nonneg h3'
         omega
       have hm : b3.len - b2.len = k :=
         lenCheck_ne b3.len b2.len k _ hlb Hb2l.2 (by rw [csEncC_length]; exact (Hkk (hcs w rfl)).1)
       have huk := lenCheck b3.len b2.len k _ hlb Hb2l.2 hm
       simp only [hm, _root_.decide_true, Bool.not_true]
       wp_auto
       rw [huk])
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b9 ⟨Hb, Hcap, HUs, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b9 Hwf.1 $$ [$Hk $Hk1]
    iapply HΦ
    first
      | (ihave Hc2 : walCsOwnOpt pc (some w) csc' $$ [Hc]
         · simp only [walCsOwnOpt]; iexact Hc
         isplitl [Hst HI HT HC Hc2 HU HUs Hsc]
         · iexists csc'
           isplitl
           · iapply (snapOwnPin_fold l _ st _ _ _ us _ _ Hl Huf) $$ Hst HI HIc HT HTc HC Hc2 HU HUs Hsc
           ipureintro; intro h; rw [(Hkk (hcs w rfl)).2, (Hf h).2 w rfl]
         rw [snapEnc_unfold]
         simp only [WalSnapC.csC, Option.map, Wire.tag, List.append_assoc, List.append_nil]
         iframe)
      | (ihave Hc2 : walCsOwnOpt null none csc $$ []
         · simp only [walCsOwnOpt]; ipureintro; first | rfl | trivial
         isplitl [Hst HI HT HC Hc2 HU HUs Hsc]
         · iexists csc
           isplitl
           · iapply (snapOwnPin_fold l _ st _ _ _ us _ _ Hl Huf) $$ Hst HI HIc HT HTc HC Hc2 HU HUs Hsc
           ipureintro; intro _; rfl
         rw [snapEnc_unfold]
         simp only [WalSnapC.csC, Option.map, Wire.tag, List.append_assoc, List.append_nil]
         iframe)


/-- **On an owned snapshot** (`specOwned`, 2026-12-12, pbfrac): `specOwnedAt` at the snapshot's conf state
pointer (`snapOwnP_pin`). -/
theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelAppend.wp_proofOwned
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_SizeCS : raftpb.ConfState.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_AppendCS : raftpb.ConfState.PbModelAppend.specOwned (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelAppend.specOwned (GF := GF) (hG := hG) := by
  intro l c sc csc b bs cached hsz
  wp_start_folded as ⟨Hm, %Hf, Hb, Hcap⟩
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  ihave ⟨%pc, Hm⟩ := (snapOwnP_pin l c sc csc).1 $$ Hm
  wp_apply (go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelAppend.wp_proofOwnedAt wp_AppendTag
    wp_AppendVarint wp_SizeCS wp_AppendCS l c sc csc pc b bs cached hsz) $$ [$Hat $Hm $Hb $Hcap]
    as %b' ⟨⟨%csc', Hm, %Hc⟩, Hb, Hcap, Hk⟩
  · ipureintro; exact Hf
  iapply HΦ
  iframe Hb Hcap Hk
  iexists csc'
  isplitl
  · iapply (snapOwnP_pin l c sc csc').2
    iexists pc
    iexact Hm
  ipureintro; exact Hc

end proof

end EtcdGrove
end Perennial
