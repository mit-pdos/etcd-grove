/- Lean-first (no Rocq counterpart).

**Constructor and boot-step preservation laws for `srvPrI`** (the restart rest-bucket invariant excluding the
first-start `bootWinOk` arm, `SaveRtCert.lean`), enabling the saved-CI selected restart walk (`bootstrap` and
`NewServer`) to stay on `srvPrI` throughout without touching `SrvPrFinalize.lean`, `AuthKitPr.lean`,
`SrvPrNoGrant.lean`, or `WriterStage.lean`:
* `srvPrI_rbUpdS_memBkts`: `cluster.Finalize`'s `MustCreateBackendBuckets` keeps `srvPrI` (the image arm of
  `restImg_withMemBkts`).
* `srvPrI_rbUpdAll_noGrant`: lessor's deletes with `lg = false` keep `srvPrI` (the image arm of
  `restImg_rbDel_noGrant`).
* `srvPrI_rbUpdS_lease`: `NewLessor`'s `lease` bucket creation keeps `srvPrI` (the image arm of
  `srvPr_rbUpdS_lease`).
* `srvPrI_authKitWin`: `NewAuthStore`'s `CreateAuthBuckets` and `saveRev1` keep `srvPrI` (the image arm of
  `AuthKitPr`: `saveRev1` is vacuous since `1 ≤ rev`).
* `srvPrI_rbUpdS_alarm`: `restoreAlarms`'s `alarm` bucket creation keeps `srvPrI` (the image arm of
  `srvPr_rbUpdS_alarm`).
* `srvPrI_restartNames`, `ilCertI_restartNames`, `srvHkRowPropI`: `restartNames` congruence lemmas and
  shared defs-tier `srvHkRowPropI` for `NewServer.specRCoreSelRt` and `RestartWalkRtDefs`.
* `stagePrI` and `installedSelectionI`: `srvPrI` counterpart of `WriterStage.stagePr` / `installedSelection`.

Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SaveRtCert
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrFinalize
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrNoGrant
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthKitPr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRFacts

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section pure
variable [GooseExts]

private theorem memBkt_restBucketsI {n : GoString}
    (h : n = go!"cluster" ∨ n = go!"members_removed" ∨ n = go!"members") :
    n ∈ restBuckets ∧ ¬ auth.authBkts n ∧ mvcc.leaseName ≠ n := by
  rcases h with rfl | rfl | rfl <;> refine ⟨by decide, ?_, by decide⟩ <;>
    simp [auth.authBkts]

/-- I-L. `restImgI` survives `schema.withMemBkts` (the image arm of `restImg_withMemBkts`). -/
theorem restImgI_withMemBkts {γr : ReadNames} {k0 : Nat} {A : List EntryModel}
    {r v0 v1 : GMap GoString backend.BktData}
    (h0 : ∀ n, v0.lookup n = r.lookup n) (h1 : ∀ n, v1.lookup n = (schema.withMemBkts r).lookup n)
    (hA : restImgI γr k0 A v0) : restImgI γr k0 A v1 := by
  have hoff : ∀ n, ¬ (n = go!"cluster" ∨ n = go!"members_removed" ∨ n = go!"members") →
      v1.lookup n = v0.lookup n := by
    intro n hn
    rw [h1, schema.withMemBkts_lookup, ite_eq_right hn, h0]
  have hpres : ∀ n, (n = go!"cluster" ∨ n = go!"members_removed" ∨ n = go!"members") →
      (v0.lookup n).isSome → v1.lookup n = v0.lookup n := by
    intro n hn hs
    rw [h1, schema.withMemBkts_lookup, ite_eq_left hn, h0]
    rw [h0] at hs
    unfold backend.bktOf
    cases e : r.lookup n with
    | none => rw [e] at hs; simp at hs
    | some x => rfl
  obtain ⟨⟨f, hf, hD⟩, ha⟩ := hA
  have heq : ∀ n ∈ restBuckets, v1.lookup n = v0.lookup n := by
    intro n _
    by_cases hn : n = go!"cluster" ∨ n = go!"members_removed" ∨ n = go!"members"
    · obtain ⟨hr, hna, hl⟩ := memBkt_restBucketsI hn
      apply hpres n hn
      rw [hD n hr hna, restLeasesWith_lookup_other _ _ _ n hl, restModelAt_eq_take]
      apply restModel_isSome
      rcases hn with rfl | rfl | rfl <;> simp [restBoot, restBootBk]
    · exact hoff n hn
  refine ⟨⟨f, hf, fun n hn hna => (heq n hn).trans (hD n hn hna)⟩, ?_⟩
  have hdo : authDataOf v1 = authDataOf v0 := by
    unfold authDataOf
    rw [heq go!"auth" (by decide), heq go!"authUsers" (by decide), heq go!"authRoles" (by decide)]
  unfold authBucketsAt at ha ⊢
  rw [hdo]; exact ha

/-- I-L. `restImgI` survives `mvcc.rbDel` on `lease` when the applied table is empty (image arm of
`restImg_rbDel_noGrant`). -/
theorem restImgI_rbDel_noGrant {γr : ReadNames} {k0 : Nat} {A : List EntryModel}
    {v : GMap GoString backend.BktData} (k : GoString)
    (hids : (appliedTableM γr A).ids = []) (hv : restImgI γr k0 A v) :
    restImgI γr k0 A (mvcc.rbDel v mvcc.leaseName k) := by
  obtain ⟨⟨f, hf, hD⟩, ha⟩ := hv
  have hl : v.lookup mvcc.leaseName = some ∅ := by
    have := hD mvcc.leaseName (by unfold restBuckets mvcc.restBuckets; exact List.mem_cons_self ..)
      (by unfold auth.authBkts; decide)
    rw [this]
    have hT : (kvLeases γr.kv (γr.raft.pre ++ A)).ids = [] := by
      rw [← appliedTableM_true]; exact hids
    rw [hT, apply.restLeasesWith_nil, restModelAt_eq_take]
    exact restModel_lease _ _ _
  have heq : ∀ n ∈ restBuckets, (mvcc.rbDel v mvcc.leaseName k).lookup n = v.lookup n := by
    intro n _
    unfold mvcc.rbDel
    rw [hl]
    simp only [Option.getD_some, bktData_delete_empty]
    by_cases h : mvcc.leaseName = n
    · subst h; rw [GMap.lookup_insert, hl]
    · rw [GMap.lookup_insert_ne _ _ h]
  refine ⟨⟨f, hf, fun n hn hna => (heq n hn).trans (hD n hn hna)⟩, ?_⟩
  have hdo : authDataOf (mvcc.rbDel v mvcc.leaseName k) = authDataOf v := by
    unfold authDataOf
    rw [heq go!"auth" (by decide), heq go!"authUsers" (by decide), heq go!"authRoles" (by decide)]
  unfold authBucketsAt at ha ⊢
  rw [hdo]; exact ha

/-- I-L. `restImgI` survives `authReal.crAuth` (image arm of `restImg_crAuth`). -/
theorem restImgI_crAuth {γr : ReadNames} {k0 : Nat} {A : List EntryModel} {v : GMap GoString backend.BktData}
    (hv : restImgI γr k0 A v) : restImgI γr k0 A (authReal.crAuth v) := by
  have hl : crKeep v (authReal.crAuth v) := by
    have hm : ∀ i, i < 3 → authReal.crNames.getD i [] ∈ authReal.authBktL := by
      intro i hi
      rcases i with _ | _ | _ | i
      · simp [authReal.crNames, authReal.authBktL, authReal.authBI_name]
      · simp [authReal.crNames, authReal.authBktL, authReal.authUsersBI_name]
      · simp [authReal.crNames, authReal.authBktL, authReal.authRolesBI_name]
      · omega
    show crKeep v (authReal.rbCr (authReal.rbCr (authReal.rbCr v (authReal.crNames.getD 0 []))
      (authReal.crNames.getD 1 [])) (authReal.crNames.getD 2 []))
    exact crKeep_rbCr (hm 2 (by omega)) (crKeep_rbCr (hm 1 (by omega)) (crKeep_rbCr (hm 0 (by omega))
      (fun n => Or.inl rfl)))
  have hgd : ∀ n, ((authReal.crAuth v).lookup n).getD ∅ = (v.lookup n).getD ∅ := by
    intro n; rcases hl n with h | ⟨-, h0, h1⟩
    · rw [h]
    · rw [h0, h1]; rfl
  obtain ⟨⟨f, hf, hD⟩, ha⟩ := hv
  refine ⟨⟨f, hf, fun n hn hna => ?_⟩, ?_⟩
  · rcases hl n with h | ⟨hn', -, -⟩
    · rw [h]; exact hD n hn hna
    · exfalso; apply hna
      simp only [authReal.authBktL, List.mem_cons, List.not_mem_nil, _root_.or_false] at hn'
      simp only [auth.authBkts]; rcases hn' with rfl | rfl | rfl <;> simp
  · have hdo : authDataOf (authReal.crAuth v) = authDataOf v := by
      unfold authDataOf; rw [hgd, hgd, hgd]
    unfold authBucketsAt at ha ⊢
    rw [hdo]; exact ha

/-- I-L. `saveRev1` is vacuous on `restImgI` (every image's auth state has revision ≥ 1). -/
theorem restImgI_saveRev1 {γr : ReadNames} {k0 : Nat} {A : List EntryModel} {v : GMap GoString backend.BktData}
    {st : auth.AuthState} {x : w64} (hst : authReal.authAt st (backend.bktOf v go!"auth")) (h0 : st.revision = 0)
    (hx : uint.nat x = 1) (hv : restImgI γr k0 A v) :
    restImgI γr k0 A (authReal.rbWr v (authReal.authWrRb (.saveRev x))) := by
  have h1 : uint.nat (schema.revisionOf ⟨backend.bktOf v go!"auth", ∅, ∅⟩) = 0 := hst.2.1.trans h0
  obtain ⟨-, ha⟩ := hv
  exfalso
  have hpos : 1 ≤ (srvImgModelOn γr A).2.2.2.2.revision :=
    kvRaftOfOn_rev_pos _ _ _ A rfl
  have hlt := ha.2
  have hr : (backend.bktOf v go!"auth").lookup schema.authRevisionKey =
      some (u64Be (W64 (srvImgModelOn γr A).2.2.2.2.revision)) := ha.1.2.2.1
  have hdec : schema.revisionOf ⟨backend.bktOf v go!"auth", ∅, ∅⟩ =
      W64 (srvImgModelOn γr A).2.2.2.2.revision := by
    unfold schema.revisionOf; simp only [hr, beToU64_u64Be]
  rw [hdec] at h1
  word

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

open etcd_dist.Skel

/-- I-L. `Finalize.specPr`'s update at `srvPrI`. -/
theorem srvPrI_rbUpdS_memBkts (γr : ReadNames) (k0 : Nat) (γls : GName) (r : GMap GoString backend.BktData) :
    ⊢ backend.rbUpdS (GF := GF) (srvPrI γr k0 γls) (fun _ => True) r (schema.withMemBkts r) := by
  iunfold backend.rbUpdS
  iintro %v0 %v1 %h0 %h1 %_ HP
  iunfold srvPrI at HP
  icases HP with ⟨%A, Hlb, Hls, %hA⟩
  imodintro
  iunfold srvPrI
  iexists A
  iframe Hlb Hls
  ipureintro
  exact restImgI_withMemBkts (fun n => h0 n trivial) (fun n => h1 n trivial) hA

/-- I-L. `mvcc.rbUpdAll` at `srvPrI` when no lease is granted (`lg = false`). -/
theorem srvPrI_rbUpdAll_noGrant (γr : ReadNames) (k0 : Nat) (γls : GName)
    (hpre : γr.raft.pre = []) (hlg : γr.kv.lg = false) :
    kvInv (GF := GF) γr.raft γr.kv ∗ srvRaftLogInv γr.raft ⊢ mvcc.rbUpdAll (srvPrI γr k0 γls) := by
  iintro ⟨#Hkv, #Hr⟩
  iunfold mvcc.rbUpdAll
  iintro !> %r %k
  iunfold mvcc.rbUpd
  iintro %v0 %_ Hp
  iunfold srvPrI at Hp
  icases Hp with ⟨%A, #HA, Hn, %hv⟩
  imod (restart_noGrant γr A hpre) $$ Hkv Hr HA with %Hids
  imodintro
  iunfold srvPrI
  iexists A
  iframe HA Hn
  ipureintro
  exact restImgI_rbDel_noGrant k (Hids hlg) hv

/-- I-L. `NewLessor`'s `lease` bucket creation keeps `srvPrI`. -/
theorem srvPrI_rbUpdS_lease (γr : ReadNames) (k0 : Nat) (γls : GName) (S : GoString → Prop)
    (r : GMap GoString backend.BktData) (hS : S go!"lease") :
    ⊢ backend.rbUpdS (GF := GF) (srvPrI γr k0 γls) S r (r.insert go!"lease" ((r.lookup go!"lease").getD ∅)) := by
  iunfold backend.rbUpdS
  iintro %v0 %v1 %h0 %h1 %hoff HP
  iunfold srvPrI at HP
  icases HP with ⟨%A, Hlb, Hls, %hA⟩
  imodintro
  iunfold srvPrI
  iexists A
  iframe Hlb Hls
  ipureintro
  have hv1 : v1.lookup go!"lease" = some ((v0.lookup go!"lease").getD ∅) := by
    rw [h1 _ hS, GMap.lookup_insert, ← h0 _ hS]
  have hsame : ∀ n, v1.lookup n = v0.lookup n ∨ n = go!"lease" := by
    intro n
    by_cases hn : n = go!"lease"
    · exact Or.inr hn
    · by_cases hs : S n
      · left; rw [h1 n hs, h0 n hs, GMap.lookup_insert_ne _ _ (Ne.symm hn)]
      · exact Or.inl (hoff n hs)
  obtain ⟨hk, ha⟩ := hA
  have hls := bkRestAtNALk_lease_isSome hk
  have heq : ∀ n ∈ restBuckets, v1.lookup n = v0.lookup n := by
    intro n _
    rcases hsame n with h | h
    · exact h
    · subst h
      rw [hv1]
      cases e : v0.lookup go!"lease" with
      | none => rw [e] at hls; simp at hls
      | some b => rfl
  obtain ⟨f, hf, hD⟩ := hk
  refine ⟨⟨f, hf, fun n hn hna => (heq n hn).trans (hD n hn hna)⟩, ?_⟩
  have hdo : authDataOf v1 = authDataOf v0 := by
    unfold authDataOf
    rw [heq go!"auth" (by decide), heq go!"authUsers" (by decide), heq go!"authRoles" (by decide)]
  unfold authBucketsAt at ha ⊢
  rw [hdo]; exact ha

/-- I-L. `authKitWin` at `srvPrI`. -/
theorem srvPrI_authKitWin (γr : ReadNames) (k0 : Nat) (γls : GName) :
    ⊢ authKitWin (GF := GF) (srvPrI γr k0 γls) := by
  iunfold authKitWin
  isplitr
  · iunfold authReal.crRight
    iintro !> %v0 HP
    iunfold srvPrI at HP
    icases HP with ⟨%A, Hlb, Hls, %hA⟩
    imodintro
    iunfold srvPrI
    iexists A
    iframe Hlb Hls
    ipureintro
    exact restImgI_crAuth hA
  iunfold saveRight
  iintro !> %st %x %h0 %hx
  iunfold authReal.RbA_Pr
  iintro %v0 %hst HP
  iunfold srvPrI at HP
  icases HP with ⟨%A, Hlb, Hls, %hA⟩
  imodintro
  iunfold srvPrI
  iexists A
  iframe Hlb Hls
  ipureintro
  exact restImgI_saveRev1 hst h0 hx hA

/-- I-L. `restoreAlarms`'s `alarm` bucket creation keeps `srvPrI`. -/
theorem srvPrI_rbUpdS_alarm (γr : ReadNames) (k0 : Nat) (γls : GName) (S : GoString → Prop)
    (r : GMap GoString backend.BktData) (hS : S go!"alarm") :
    ⊢ backend.rbUpdS (GF := GF) (srvPrI γr k0 γls) S r (r.insert go!"alarm" ((r.lookup go!"alarm").getD ∅)) := by
  iunfold backend.rbUpdS
  iintro %v0 %v1 %h0 %h1 %hoff HP
  iunfold srvPrI at HP
  icases HP with ⟨%A, Hlb, Hls, %hA⟩
  imodintro
  iunfold srvPrI
  iexists A
  iframe Hlb Hls
  ipureintro
  have hv1 : v1.lookup go!"alarm" = some ((v0.lookup go!"alarm").getD ∅) := by
    rw [h1 _ hS, GMap.lookup_insert, h0 _ hS]
  have hsame : ∀ n, v1.lookup n = v0.lookup n ∨ n = go!"alarm" := by
    intro n
    by_cases hn : n = go!"alarm"
    · exact Or.inr hn
    · by_cases hs : S n
      · left; rw [h1 n hs, h0 n hs, GMap.lookup_insert_ne _ _ (Ne.symm hn)]
      · exact Or.inl (hoff n hs)
  obtain ⟨hk, ha⟩ := hA
  have hv0 : v1.lookup go!"alarm" = v0.lookup go!"alarm" := by
    have h := bkRestAtNALk_alarm hk
    rw [hv1]; cases e : v0.lookup go!"alarm" with
    | none => rw [e] at h; cases h
    | some b => rfl
  have heq : ∀ n ∈ restBuckets, v1.lookup n = v0.lookup n := by
    intro n _
    rcases hsame n with h | h
    · exact h
    · subst h; exact hv0
  obtain ⟨f, hf, hD⟩ := hk
  refine ⟨⟨f, hf, fun n hn hna => (heq n hn).trans (hD n hn hna)⟩, ?_⟩
  have hdo : authDataOf v1 = authDataOf v0 := by
    unfold authDataOf
    rw [heq go!"auth" (by decide), heq go!"authUsers" (by decide), heq go!"authRoles" (by decide)]
  unfold authBucketsAt at ha ⊢
  rw [hdo]; exact ha

/-- `restImgI` congruence across `restartNames`. -/
theorem restImgI_restartNames {γ : SrvRaft} {ρo ρ : ReqNames} {k0 : Nat} {A : List EntryModel}
    {v : GMap GoString backend.BktData}
    (hR : ρ.rd.raft = ⟨γ, [], W64 0⟩) (hN : restartNames ρo ρ) :
    restImgI { ρo.rd with raft := ⟨γ, [], W64 0⟩ } k0 A v = restImgI ρ.rd k0 A v := by
  obtain ⟨-, ⟨_, h2, h3, h4, _, _, _, _, _, _, _, _, _, _, _, _, ht⟩, -, -⟩ := hN
  unfold restImgI srvImgModelOn kvLeases kvModel kvFold
  simp only [hR, h2, h3, h4, ht]

/-- `srvPrI` congruence across `restartNames`. -/
theorem srvPrI_restartNames {γ : SrvRaft} {ρo ρ : ReqNames} {k0 : Nat} {γls : GName}
    (hR : ρ.rd.raft = ⟨γ, [], W64 0⟩) (hN : restartNames ρo ρ) :
    srvPrI (GF := GF) { ρo.rd with raft := ⟨γ, [], W64 0⟩ } k0 γls = srvPrI ρ.rd k0 γls := by
  funext v
  unfold srvPrI
  simp only [hR, restImgI_restartNames hR hN]

/-- `ilCertI` congruence across `restartNames`. -/
theorem ilCertI_restartNames {γ : SrvRaft} {ρo ρ : ReqNames} {k0 m0 : Nat}
    (hR : ρ.rd.raft = ⟨γ, [], W64 0⟩) (hN : restartNames ρo ρ) :
    ilCertI (GF := GF) { ρo.rd with raft := ⟨γ, [], W64 0⟩ } k0 m0 = ilCertI ρ.rd k0 m0 := by
  funext v i
  unfold ilCertI
  have h1 : ∀ A, restImgI { ρo.rd with raft := ⟨γ, [], W64 0⟩ } k0 A v = restImgI ρ.rd k0 A v :=
    fun A => restImgI_restartNames hR hN
  simp only [hR, h1]

open Classical in
/-- `srvPrI` counterpart of `WriterStage.stagePr`: at the Stage 1 names `srvPrI` (at `γr.raft.raft.boot.length`),
else `True`. -/
def stagePrI (γr : ReadNames) (_k0 : Nat) (ls : GName) : GMap GoString backend.BktData → IProp GF :=
  if stageNames γr then srvPrI γr γr.raft.raft.boot.length ls else fun _ => iprop(True)

/-- At the Stage 1 names (`lm = .none`, `au = false`), `(stageLink γil, stagePrI)` is `(writerLink, srvPrI)`. -/
theorem installedSelectionI (γil : GName) (γr : ReadNames) (k0 : Nat) (lw ls : GName)
    (hlm : γr.kv.lm = .none) (hau : γr.kv.au = false) :
    stageLink (GF := GF) γil γr k0 lw = writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil ∧
      stagePrI (GF := GF) γr k0 ls = srvPrI γr γr.raft.raft.boot.length ls := by
  simp only [stageLink, stagePrI, ite_eq_left (show stageNames γr from ⟨hlm, hau⟩), and_self]

end defs

end EtcdGrove
end Perennial
