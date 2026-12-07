/-
Lean-first (no Rocq counterpart).

The proof of `server.runOp`: the guard (`writes`) answers `codeBad` exactly when the model does; then
each kind as `applyA` (through `applyA_ok`/`applyOkA`): the whole-database read (`hashRead`), the
snapshot (`server.snapshot`, at the read-only view), the bucket writes (`Tx.CreateBucketIfNotExists`,
`Tx.DeleteBucket`, whose failures `opOk`/`opFits` exclude, and whose not-found error is the variable
`ErrBucketNotFound` holds), and the bucket operations after `Tx.Bucket` (`Bucket.Get`, whose value is
non-nil iff the key is present by `valsNE`, the readers `unsafeRange`/`upToKey`/`forEach`,
`Bucket.Put`/`Bucket.Delete`). `valsNE` is kept by every write (`valsNE_*`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__runOp
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.writes
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.hashRead
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__snapshot
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.unsafeRange
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.upToKey
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.forEach
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvLemmas
public import Spec.go_etcd_io.bbolt.Tx__CreateBucketIfNotExists
public import Spec.go_etcd_io.bbolt.Tx__DeleteBucket
public import Spec.go_etcd_io.bbolt.Tx__Bucket
public import Spec.go_etcd_io.bbolt.Bucket__Get
public import Spec.go_etcd_io.bbolt.Bucket__Cursor
public import Spec.go_etcd_io.bbolt.Bucket__Put
public import Spec.go_etcd_io.bbolt.Bucket__Delete

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

/-- `valsNE` after a bucket is set to one with non-empty values. -/
private theorem valsNE_insert (D : Data) (n : GoString) (b : BktData) (hD : valsNE D)
    (hb : ∀ k v, b !! k = some v → v ≠ []) : valsNE (GMap.insert n b D) := by
  intro n' b' k v h1 h2
  rw [GMap.lookup_insert_Some] at h1
  rcases h1 with ⟨rfl, rfl⟩ | ⟨-, h1⟩
  · exact hb k v h2
  · exact hD n' b' k v h1 h2

/-- `valsNE` after a bucket is deleted. -/
private theorem valsNE_delete (D : Data) (n : GoString) (hD : valsNE D) :
    valsNE (GMap.delete n D) := by
  intro n' b' k v h1 h2
  rw [GMap.lookup_delete_Some] at h1
  exact hD n' b' k v h1.2 h2

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

theorem server.runOp.wp_proof
    (wp_writes : writes.spec (GF := GF) (hG := hG))
    (wp_hashRead : hashRead.spec (GF := GF) (hG := hG))
    (wp_snapshot : server.snapshot.spec (GF := GF) (hG := hG))
    (hCreate : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.CreateBucketIfNotExists.spec (GF := GF) (hG := hG))
    (hDelBkt : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.DeleteBucket.spec (GF := GF) (hG := hG))
    (hBucket : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.Bucket.spec (GF := GF) (hG := hG))
    (hGet : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Bucket.Get.spec (GF := GF) (hG := hG))
    (hCursor : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Bucket.Cursor.spec (GF := GF) (hG := hG))
    (wp_unsafeRange : unsafeRange.spec (GF := GF) (hG := hG))
    (wp_upToKey : upToKey.spec (GF := GF) (hG := hG))
    (wp_forEach : forEach.spec (GF := GF) (hG := hG))
    (hPut : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Bucket.Put.spec (GF := GF) (hG := hG))
    (hDelete : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Bucket.Delete.spec (GF := GF) (hG := hG)) :
    server.runOp.spec (GF := GF) (hG := hG) := by
  intro _ _ _ _ _ s tx γ q T w op sn rr hok hfits hrw hq hro hv
  wp_start as ⟨#Hsnap, Htx, Hl2, Hrd⟩
  try wp_auto
  have hgood : ¬((writesA op.Kind' = true ∧ w = false) ∨ (op.Kind' = kSnapshot ∧ w = true)) := by
    obtain ⟨-, h1, h2, -⟩ := hok
    rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · rw [h1 rfl] at h; cases h
    · exact h2 rfl h
  rw [applyA_ok T.cur w op hgood]
  wp_apply wp_writes
  try wp_auto
  cases hwr : writesA op.Kind'
  · try wp_auto
    wp_if_destruct
    · -- a snapshot: in a read-only transaction
      have hw : w = false := by
        cases w
        · rfl
        · exact absurd Hif (hok.2.2.1 rfl)
      subst hw
      try wp_auto
      repeat' wp_if_destruct
      all_goals try (exfalso; clear hro hq hrw hv; simp_all [writesA, kPut, kDelete, kCreateBucket, kDeleteBucket, kSnapshot]; done)
      have hT := hro rfl
      generalize T.cur = D at hT
      subst hT
      have happ : ∀ D', applyOkA D' op = (D', { dump := dumpA D' }) := by
        intro D'; unfold applyOkA; rw [ite_eq_left (Or.inr (show op.Kind' = kSnapshot from Hif))]
      rw [happ]
      wp_apply (wp_snapshot s tx γ q D sn rr) $$ [$Hsnap $Htx $Hl2 $Hrd] as %r ⟨Htx, Hl2, Hrd, %rA, Hr, %HrA⟩
      try wp_auto
      iapply HΦ
      iframe Hl2 Hrd
      iexists bbolt.TxView.ro D, rA
      iframe Htx
      iframe Hr
      ipureintro
      refine ⟨hrw, rfl, rfl, fun _ => rfl, hv, ?_⟩
      rcases HrA with h | h
      · exact Or.inl h
      · exact Or.inr ⟨Hif, by rw [h]⟩
    · try wp_auto
      repeat' wp_if_destruct
      all_goals try (exfalso; clear hro hq hrw hv; simp_all [writesA, kPut, kDelete, kCreateBucket, kDeleteBucket, kSnapshot]; done)
      · -- the whole database
        have happ : applyOkA T.cur op = (T.cur, { dump := dumpA T.cur }) := by
          unfold applyOkA; rw [ite_eq_left (Or.inl (show op.Kind' = kHash from Hif))]
        rw [happ]
        wp_apply (wp_hashRead tx γ q T) $$ [$Htx] as %dsl ⟨Htx, Hd⟩
        · ipureintro; exact fun h => hq (hrw.symm.trans h)
        try wp_auto
        iapply HΦ
        iframe Hl2 Hrd
        iexists T, ({ dump := dumpA T.cur } : ResA)
        iframe Htx
        isplitl [Hd]
        · iapply resOwn_dump
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          iexact Hd
        ipureintro
        exact ⟨hrw, rfl, rfl, fun _ => rfl, hv, Or.inl rfl⟩
      · -- a bucket's reads
        wp_apply wp_string_to_bytes op.Bucket' as %nsl ⟨Hnsl, -⟩
        have hB := hBucket tx γ q T nsl op.Bucket' (DFrac.own 1) false
        simp only [Bool.false_eq_true, ↓reduceIte] at hB
        wp_apply hB $$ [$Htx $Hnsl] as %b ⟨Htx, -, Hb⟩
        · ipureintro; exact fun h => hq (hrw.symm.trans h)
        icases Hb with (⟨%Hnone, %Hbn⟩ | ⟨⟨%Hsome, %Hbnn⟩, #Hb⟩)
        · subst Hbn
          try wp_auto
          have happ : applyOkA T.cur op = (T.cur, { code := cNoBucket }) := by
            clear hro hrw hq hv
            unfold applyOkA
            simp_all [kHash, kSnapshot, kCreateBucket, kDeleteBucket]
          rw [happ]
          iapply HΦ
          iframe Hl2 Hrd
          iexists T, ({ code := cNoBucket } : ResA)
          iframe Htx
          isplitl []
          · iapply resOwn_plain
            ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          ipureintro
          exact ⟨hrw, rfl, rfl, fun _ => rfl, hv, Or.inl rfl⟩
        obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 Hsome
        rw [_root_.decide_eq_false Hbnn]
        try wp_auto
        repeat' wp_if_destruct
        all_goals try (exfalso; clear hro hq hrw hv; simp_all [writesA, kPut, kDelete, kCreateBucket, kDeleteBucket, kSnapshot]; done)
        · -- get
          wp_apply wp_string_to_bytes op.Key' as %ksl ⟨Hksl, -⟩
          wp_apply (hGet tx γ q T b op.Bucket' m ksl op.Key' (DFrac.own 1)) $$ [$Htx $Hb $Hksl]
            as %v ⟨Htx, -, Hv⟩
          · ipureintro; exact hm
          have happ : applyOkA T.cur op =
              (T.cur, ({ found := (m !! op.Key').isSome, val := (m !! op.Key').getD [] } : ResA)) := by
            clear hro hrw hq hv; unfold applyOkA
            simp_all [kHash, kSnapshot, kCreateBucket, kDeleteBucket, kGet]
          rw [happ]
          cases hk : m !! op.Key' with
          | none =>
            icases Hv with %Hvn
            subst Hvn
            try wp_auto
            wp_apply (wp_bytes_to_string slice.nil ([] : GoString) (DFrac.own 1)) as -
            · iapply ownSlice_nil
            try wp_auto
            iapply HΦ
            iframe Hl2 Hrd
            iexists T, ({ found := false, val := [] } : ResA)
            iframe Htx
            isplitl []
            · iapply resOwn_plain; ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            ipureintro
            exact ⟨hrw, rfl, rfl, fun _ => rfl, hv, Or.inl rfl⟩
          | some vb =>
            have hvb : vb ≠ [] := hv _ _ _ _ hm hk
            icases Hv with #Hv
            icases bbolt.txBytes_acc tx γ q T v vb $$ [$Hv $Htx] with ⟨%dqv, Hvs, Hback⟩
            ihave %Hlen := ownSlice_len $$ Hvs
            ihave Htx := Hback $$ Hvs
            have hvnn : v ≠ slice.nil := by
              rintro rfl
              have h0 := Hlen.1
              simp [slice.nil] at h0
              exact hvb (List.length_eq_zero_iff.1 (by rw [h0]; rfl))
            rw [_root_.decide_eq_false hvnn]
            try wp_auto
            wp_apply (wp_txStr tx γ q T v vb) $$ [$Hv $Htx] as Htx
            try wp_auto
            iapply HΦ
            iframe Hl2 Hrd
            iexists T, ({ found := true, val := vb } : ResA)
            iframe Htx
            isplitl []
            · iapply resOwn_plain; ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            ipureintro
            exact ⟨hrw, rfl, rfl, fun _ => rfl, hv, Or.inl rfl⟩
        · -- range
          have happ : applyOkA T.cur op = (T.cur, ({ pairs := rangeA m op } : ResA)) := by
            clear hro hrw hq hv; unfold applyOkA
            simp_all [kHash, kSnapshot, kCreateBucket, kDeleteBucket, kGet, kRange]
          rw [happ]
          wp_apply (hCursor tx γ q T b op.Bucket' m) $$ [$Htx $Hb] as %c ⟨Htx, Hc⟩
          · ipureintro; exact hm
          wp_apply (wp_unsafeRange tx c γ q T m none op) $$ [$Htx $Hc] as %psl ⟨Htx, -, Hp⟩
          try wp_auto
          iapply HΦ
          iframe Hl2 Hrd
          iexists T, ({ pairs := rangeA m op } : ResA)
          iframe Htx
          isplitl [Hp]
          · iapply resOwn_pairs
            isplitr
            · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            iexact Hp
          ipureintro
          exact ⟨hrw, rfl, rfl, fun _ => rfl, hv, Or.inl rfl⟩
        · -- up to a key
          have happ : applyOkA T.cur op = (T.cur, ({ pairs := upToA m op } : ResA)) := by
            clear hro hrw hq hv; unfold applyOkA
            simp_all [kHash, kSnapshot, kCreateBucket, kDeleteBucket, kGet, kRange, kUpTo]
          rw [happ]
          wp_apply (hCursor tx γ q T b op.Bucket' m) $$ [$Htx $Hb] as %c ⟨Htx, Hc⟩
          · ipureintro; exact hm
          wp_apply (wp_upToKey tx c γ q T m none op) $$ [$Htx $Hc] as %psl ⟨Htx, -, Hp⟩
          try wp_auto
          iapply HΦ
          iframe Hl2 Hrd
          iexists T, ({ pairs := upToA m op } : ResA)
          iframe Htx
          isplitl [Hp]
          · iapply resOwn_pairs
            isplitr
            · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            iexact Hp
          ipureintro
          exact ⟨hrw, rfl, rfl, fun _ => rfl, hv, Or.inl rfl⟩
        · -- every entry
          have happ : applyOkA T.cur op = (T.cur, ({ pairs := bktEnts m } : ResA)) := by
            clear hro hrw hq hv; unfold applyOkA
            simp_all [kHash, kSnapshot, kCreateBucket, kDeleteBucket, kGet, kRange, kUpTo, kForEach]
          rw [happ]
          wp_apply (wp_forEach tx γ q T b op.Bucket' m) $$ [$Htx $Hb] as %psl ⟨Htx, Hp⟩
          · ipureintro; exact hm
          try wp_auto
          iapply HΦ
          iframe Hl2 Hrd
          iexists T, ({ pairs := bktEnts m } : ResA)
          iframe Htx
          isplitl [Hp]
          · iapply resOwn_pairs
            isplitr
            · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            iexact Hp
          ipureintro
          exact ⟨hrw, rfl, rfl, fun _ => rfl, hv, Or.inl rfl⟩
        · -- another kind (none the checker sends)
          have happ : applyOkA T.cur op = (T.cur, ({ code := cBad } : ResA)) := by
            clear hro hrw hq hv; unfold applyOkA
            simp_all [kHash, kSnapshot, kCreateBucket, kDeleteBucket, kGet, kRange, kUpTo, kForEach,
              kPut, kDelete]
          rw [happ]
          iapply HΦ
          iframe Hl2 Hrd
          iexists T, ({ code := cBad } : ResA)
          iframe Htx
          isplitl []
          · iapply resOwn_plain; ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          ipureintro
          exact ⟨hrw, rfl, rfl, fun _ => rfl, hv, Or.inl rfl⟩
  · have hw : w = true := by
      cases w
      · rw [hok.2.1 rfl] at hwr; cases hwr
      · rfl
    subst hw
    try wp_auto
    repeat' wp_if_destruct
    all_goals try (exfalso; clear hro hq hrw hv; simp_all (config := { decide := true }) [writesA, kPut, kDelete, kCreateBucket, kDeleteBucket, kSnapshot]; done)
    all_goals (have hq1 := hq rfl; subst hq1)
    · -- create a bucket
      have hk : op.Kind' = kCreateBucket := Hif
      have hne : op.Bucket' ≠ [] := (hok.2.2.2.1 ⟨by rw [Hif]; decide, by rw [Hif]; decide⟩).1
      wp_apply wp_string_to_bytes op.Bucket' as %nsl ⟨Hnsl, -⟩
      wp_apply (hCreate tx γ T nsl op.Bucket' (DFrac.own 1)) $$ [$Htx $Hnsl] as %b %err ⟨-, Hr⟩
      · ipureintro; exact ⟨hrw, hfits.1 hk⟩
      have hlen : ¬ op.Bucket'.length = 0 := fun h => hne (List.length_eq_zero_iff.1 h)
      rw [ite_eq_right hlen]
      icases Hr with ⟨%Herr, #-, Htx⟩
      subst Herr
      try wp_auto
      have happ : applyOkA T.cur op = (if (T.cur !! op.Bucket').isSome then (T.cur, ({} : ResA))
          else (GMap.insert op.Bucket' ∅ T.cur, ({} : ResA))) := by
        unfold applyOkA
        rw [ite_eq_right (show ¬(op.Kind' = kHash ∨ op.Kind' = kSnapshot) by rw [hk]; decide), ite_eq_left hk]
      rw [happ]
      iapply HΦ
      iframe Hl2 Hrd
      iexists (if T.cur !! op.Bucket' = none then T.setBkt op.Bucket' ∅ else T), ({} : ResA)
      iframe Htx
      isplitl []
      · iapply resOwn_plain; ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ipureintro
      cases hn : T.cur !! op.Bucket' with
      | none =>
        rw [ite_eq_left rfl]
        refine ⟨hrw, rfl, rfl, (fun h => by cases h), ?_, Or.inl rfl⟩
        exact valsNE_insert _ _ _ hv (fun k v h => by simp at h)
      | some b0 =>
        rw [ite_eq_right (Option.some_ne_none b0)]
        exact ⟨hrw, rfl, rfl, (fun h => by cases h), hv, Or.inl rfl⟩
    · -- delete a bucket
      have hk : op.Kind' = kDeleteBucket := Hif
      have hne : op.Bucket' ≠ [] := (hok.2.2.2.1 ⟨by rw [Hif]; decide, by rw [Hif]; decide⟩).1
      ihave #Hep : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt.errors $$ []
      · iPkgInit
      ihave Hei : (go_etcd_io.bbolt.errors.bboltErrorsInit : IProp GF) $$ []
      · iapply isPkgInit_access $$ Hep
      icases Hei with ⟨%e, #He, %Hel, -⟩
      obtain ⟨Ty, l, hty, hev⟩ := Hel.1
      obtain ⟨ety, ev⟩ := e
      simp only at hty hev
      subst hty hev
      wp_apply wp_string_to_bytes op.Bucket' as %nsl ⟨Hnsl, -⟩
      wp_apply (hDelBkt tx γ T nsl op.Bucket' (DFrac.own 1)) $$ [$Htx $Hnsl] as %err ⟨-, Hr⟩
      · ipureintro; exact hrw
      have happ : applyOkA T.cur op = (if (T.cur !! op.Bucket').isSome
          then (GMap.delete op.Bucket' T.cur, ({ found := true } : ResA)) else (T.cur, ({} : ResA))) := by
        unfold applyOkA
        rw [ite_eq_right (show ¬(op.Kind' = kHash ∨ op.Kind' = kSnapshot) by rw [hk]; decide),
          ite_eq_right (show ¬ op.Kind' = kCreateBucket by rw [hk]; decide), ite_eq_left hk]
      rw [happ]
      icases Hr with (⟨%Hn, Htx, #Herr⟩ | ⟨%Hn, -, -⟩ | ⟨%Hn, Htx⟩)
      · icombine He Herr gives %Heq
        subst Heq
        try wp_auto
        iapply HΦ
        iframe Hl2 Hrd
        iexists T, ({} : ResA)
        iframe Htx
        isplitl []
        · iapply resOwn_plain; ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        ipureintro
        rw [Hn]
        exact ⟨hrw, rfl, rfl, (fun h => by cases h), hv, Or.inl rfl⟩
      · exact absurd Hn.1 hne
      · obtain ⟨Hn, Herr⟩ := Hn
        subst Herr
        try wp_auto
        obtain ⟨m0, hm0⟩ := Option.ne_none_iff_exists'.1 Hn
        iapply HΦ
        iframe Hl2 Hrd
        iexists T.dropBkt op.Bucket', ({ found := true } : ResA)
        iframe Htx
        isplitl []
        · iapply resOwn_plain; ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        ipureintro
        rw [hm0]
        exact ⟨hrw, rfl, rfl, (fun h => by cases h), valsNE_delete _ _ hv, Or.inl rfl⟩
    · -- a bucket's writes
      wp_apply wp_string_to_bytes op.Bucket' as %nsl ⟨Hnsl, -⟩
      have hB := hBucket tx γ 1 T nsl op.Bucket' (DFrac.own 1) false
      simp only [Bool.false_eq_true, ↓reduceIte] at hB
      wp_apply hB $$ [$Htx $Hnsl] as %b ⟨Htx, -, Hb⟩
      · ipureintro; exact fun _ => trivial
      icases Hb with (⟨%Hnone, %Hbn⟩ | ⟨⟨%Hsome, %Hbnn⟩, #Hb⟩)
      · subst Hbn
        try wp_auto
        have happ : applyOkA T.cur op = (T.cur, { code := cNoBucket }) := by
          clear hro hrw hq hv
          unfold applyOkA
          simp_all [kHash, kSnapshot, kCreateBucket, kDeleteBucket]
        rw [happ]
        iapply HΦ
        iframe Hl2 Hrd
        iexists T, ({ code := cNoBucket } : ResA)
        iframe Htx
        isplitl []
        · iapply resOwn_plain
          ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        ipureintro
        exact ⟨hrw, rfl, rfl, (fun h => by cases h), hv, Or.inl rfl⟩
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 Hsome
      rw [_root_.decide_eq_false Hbnn]
      try wp_auto
      repeat' wp_if_destruct
      all_goals try (exfalso; clear hro hq hrw hv; simp_all (config := { decide := true }) [writesA, kPut, kDelete, kCreateBucket, kDeleteBucket, kSnapshot]; done)
      · -- put
        have hk : op.Kind' = kPut := Hif
        have hne : op.Key' ≠ [] := (hok.2.2.2.1 ⟨by rw [Hif]; decide, by rw [Hif]; decide⟩).2
        have hval := (hok.2.2.2.2.1 hk).1
        have hfit := hfits.2 hk
        have happ : applyOkA T.cur op =
            (GMap.insert op.Bucket' (GMap.insert op.Key' op.Val' m) T.cur, ({} : ResA)) := by
          clear hro hrw hq hv; unfold applyOkA
          simp_all [kHash, kSnapshot, kCreateBucket, kDeleteBucket, kGet, kRange, kUpTo, kForEach, kPut]
        rw [happ]
        wp_apply wp_string_to_bytes op.Key' as %ksl ⟨Hksl, -⟩
        wp_apply wp_string_to_bytes op.Val' as %vsl ⟨Hvsl, -⟩
        imod ownSlice_persist $$ Hvsl with #Hvsl
        wp_apply (hPut tx γ T b op.Bucket' m ksl vsl op.Key' op.Val' (DFrac.own 1) DFrac.discard)
          $$ [$Htx $Hb $Hksl $Hvsl] as %err ⟨-, Herr⟩
        · ipureintro; exact ⟨hrw, hm⟩
        have hcond : ¬(op.Key'.length = 0 ∨ bbolt.maxKeySize < op.Key'.length ∨
            bbolt.bboltEntryMax < op.Key'.length + op.Val'.length) := by
          have := List.length_pos_iff.2 hne
          omega
        rw [ite_eq_right hcond]
        icases Herr with ⟨%Herr, -, Htx⟩
        subst Herr
        try wp_auto
        iapply HΦ
        iframe Hl2 Hrd
        iexists T.setBkt op.Bucket' (GMap.insert op.Key' op.Val' m), ({} : ResA)
        iframe Htx
        isplitl []
        · iapply resOwn_plain; ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        ipureintro
        refine ⟨hrw, rfl, rfl, (fun h => by cases h), ?_, Or.inl rfl⟩
        refine valsNE_insert _ _ _ hv (fun k' v' h => ?_)
        rw [GMap.lookup_insert_Some] at h
        rcases h with ⟨-, rfl⟩ | ⟨-, h⟩
        · exact hval
        · exact hv _ _ _ _ hm h
      · -- delete
        have happ : applyOkA T.cur op =
            (GMap.insert op.Bucket' (GMap.delete op.Key' m) T.cur, ({} : ResA)) := by
          clear hro hrw hq hv; unfold applyOkA
          simp_all [kHash, kSnapshot, kCreateBucket, kDeleteBucket, kGet, kRange, kUpTo, kForEach, kPut,
            kDelete]
        rw [happ]
        wp_apply wp_string_to_bytes op.Key' as %ksl ⟨Hksl, -⟩
        have hD := hDelete tx γ T b op.Bucket' m ksl op.Key' (DFrac.own 1) true
        simp only [↓reduceIte] at hD
        wp_apply hD $$ [$Htx $Hb $Hksl] as ⟨Htx, -⟩
        · ipureintro; exact ⟨hrw, hm⟩
        try wp_auto
        iapply HΦ
        iframe Hl2 Hrd
        iexists T.setBkt op.Bucket' (GMap.delete op.Key' m), ({} : ResA)
        iframe Htx
        isplitl []
        · iapply resOwn_plain; ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        ipureintro
        refine ⟨hrw, rfl, rfl, (fun h => by cases h), ?_, Or.inl rfl⟩
        refine valsNE_insert _ _ _ hv (fun k' v' h => ?_)
        rw [GMap.lookup_delete_Some] at h
        exact hv _ _ _ _ hm h.2

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
