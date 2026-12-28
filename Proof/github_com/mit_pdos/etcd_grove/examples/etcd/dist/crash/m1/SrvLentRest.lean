/- I-L, I-B. Once the lock carries a complete rest image, the ordinary
save hook suffices even for a database opened at index zero. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SaveRtCert
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentMeta
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.SrvHkSaved
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRecvFacts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestLeased
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrFinalize

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi
open _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3
open go_etcd_io.etcd.server.v3.storage.schema

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. The boot window allows missing buckets. A complete image already
has the non-auth buckets and an auth revision, so the only possible
boot-window values are the initialized values for the empty prefix. -/
theorem restImgI_nil_of_bootWinOk (γr : ReadNames) (k0 : Nat) (v : Data) (A : List EntryModel)
    (hpre : γr.raft.pre = []) (hw : bootWinOk v) (h : restImgI γr k0 A v) :
    restImgI γr k0 [] v := by
  have ha : v.lookup go!"auth" = bootRestView.lookup go!"auth" := by
    have hr := h.2.1.2.2.1
    simp only [authDataOf] at hr
    rcases hw go!"auth" (by decide) with he | he | he
    · simp [he] at hr
    · simp [he] at hr
    exact he
  have hem (n : GoString) (hn : n ∈ mvcc.restBuckets) (hne : n ≠ go!"auth") :
      bootRestView.lookup n = some ∅ ∧ restBootBk.lookup n = some ∅ := by
    simp only [mvcc.restBuckets, List.mem_cons, List.not_mem_nil] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfalse <;>
      first | contradiction | simp [bootRestView, authBucketsAfter, restBootBk]
  have he (n : GoString) (hn : n ∈ mvcc.restBuckets) (hne : n ≠ go!"auth") :
      (v.lookup n).getD ∅ = ∅ := by
    rcases hw n hn with e | e | e <;> rw [e] <;> try rfl
    rw [(hem n hn hne).1]; rfl
  constructor
  · rw [hpre, List.nil_append]
    refine ⟨id, ⟨leaseTTLsGeReq_nil _, leaseTTLsMt_nil _ _⟩, ?_⟩
    intro n hn hna
    have hn' : n ≠ go!"auth" := by rintro rfl; exact hna (by simp [auth.authBkts])
    have hp : (v.lookup n).isSome := by
      by_cases hl : mvcc.leaseName = n
      · subst n; exact bkRestAtNALk_lease_isSome h.1
      obtain ⟨f, _, hd⟩ := h.1
      rw [hd n hn hna, restLeasesWith_lookup_other _ _ _ _ hl, restModelAt_eq_take]
      apply restModel_isSome
      change (restBootBk.lookup n).isSome
      rw [(hem n hn hn').2]; rfl
    rw [show (kvLeases γr.kv []).ids = [] from rfl, apply.restLeasesWith_nil]
    change v.lookup n = restBootBk.lookup n
    rw [(hem n hn hn').2]
    have hv := he n hn hn'
    cases e : v.lookup n with
    | none => simp [e] at hp
    | some x => simp [e] at hv; rw [hv]
  · have hdata : authDataOf v = authDataOf bootRestView := by
      unfold authDataOf
      rw [ha, he go!"authUsers" (by decide) (by decide), he go!"authRoles" (by decide) (by decide),
        (hem go!"authUsers" (by decide) (by decide)).1, (hem go!"authRoles" (by decide) (by decide)).1]
      rfl
    unfold authBucketsAt
    rw [hdata]
    simp only [srvImgModelOn, hpre, List.nil_append]
    exact authBucketsAt_after restBootBk

/-- I-L. The saved prefix can differ from the lock's witness. Only the
physical rest buckets have to agree. -/
theorem srvHk_zero_of_restImgI (γr : ReadNames) (k0 i : Nat) (P : BParams) (S : Data)
    (hp : ∀ b ∈ mvcc.restBuckets, P.RB b = true) (hz : γr.raft.ai0 = W64 0)
    (A : List EntryModel) (hI : restImgI γr k0 A (rbData P S)) :
    srvHk (GF := GF) γr k0 i P S ⊢ ⌜uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S⌝ := by
  iintro #Hk
  by_cases h : uint.nat (metaIdx S) = 0
  case neg => ipureintro; exact fun hz0 => False.elim (h hz0)
  icases srvHk_logAt γr k0 i P S hz $$ Hk with ⟨%B, #HB, %hlen⟩
  have hB : B = [] := List.length_eq_zero_iff.mp (hlen.symm.trans h)
  subst B
  ihave %hr := srvHk_rest_saved γr k0 i P S [] hp hz hlen $$ [$Hk $HB]
  rcases hr with hI | ⟨_, hpre, _, hw⟩
  · ipureintro; exact fun _ => hI
  ipureintro; intro _
  have hv (n) (hn : n ∈ mvcc.restBuckets) : S.lookup n = (rbData P S).lookup n := by
    rw [rbData_lookup, ite_eq_left (hp n hn)]
  have hw' : bootWinOk (rbData P S) := fun n hn => hv n hn ▸ hw n hn
  obtain ⟨⟨f, hf, hD⟩, ha⟩ := restImgI_nil_of_bootWinOk γr k0 _ A hpre hw' hI
  refine ⟨⟨f, hf, fun n hn hna => (hv n hn).trans (hD n hn hna)⟩, ?_⟩
  have hdo : authDataOf S = authDataOf (rbData P S) := by
    unfold authDataOf
    rw [hv go!"auth" (by decide), hv go!"authUsers" (by decide), hv go!"authRoles" (by decide)]
  unfold authBucketsAt at ha ⊢
  rw [hdo]; exact ha

end Perennial.EtcdGrove.etcd_dist.Skel
