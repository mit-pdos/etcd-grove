/- Leader needs only the exact, linearizable range Get on this election's prefix. -/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.Link
public import Proof.go_etcd_io.etcd.client.v3.concurrency.QueueGet

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.concurrency

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.concurrency go_etcd_io.etcd.api.v3

theorem ownerOp_exact (pfx : GoString) : (ownerOp pfx).getExact := by
  by_cases h : pfx = [] <;> simp [ownerOp, OpFull.getExact, op_simps, h] <;> word

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

def leaderClient (client : Loc) (pfx : GoString) : IProp GF :=
  iprop(∃ kv : GoInterfaceOk, clientKVAddr client ↦□ GoInterface.ok kv ∗ isQueueKV kv pfx)

instance leaderClient_persistent (client : Loc) (pfx : GoString) :
    Persistent (leaderClient (GF := GF) client pfx) := by
  unfold leaderClient; infer_instance

/-- A successful response contains exactly one leader at or after lo.
The no-leader error witnesses an empty prefix at or after lo. -/
theorem Election.Leader.wp_proofQueue
    (e s : Loc) (γ : SessionNames) (client : Loc) (id : w64) (pfx : GoString)
    (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (lo : w64) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency ∗
      levelTok 0 ∗ (isElection e s γ client id pfx leaderClient ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ etcdReached lo) }}
    (App (Val (e @!! go.GoType.PointerType Election.ty @!! go!"Leader")) (Val #(GoInterface.ok ctx)))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (R : w64) (kp : Loc) (v : EtcdKv),
        getRespRev resp R ∗ etcdReached R ∗ getRespOneKv resp kp v ∗
        leaderKvAt pfx v R ∗ ⌜sint.Z lo ≤ sint.Z R⌝) ∨
      (⌜resp = null⌝ ∗ isPkgErr ErrElectionNoLeader err ∗ ∃ R : w64, etcdReached R ∗
        □ etcdState R pfx [] ∗ ⌜sint.Z lo ≤ sint.Z R⌝) ∨
      ⌜resp = null ∧ err ≠ GoInterface.nil⌝) }} := by
  wp_start as ⟨Hlt, #He, #Hctx, #HctxC, #Hlo⟩
  ihave #He' := He
  iunfold isElection at He'
  icases He' with ⟨#Hes, #Hepfx, ⟨%Hpfx, %Hpl⟩, #Hsess, #Hcl⟩
  wp_auto
  wp_apply Session.wp_Client s γ client id $$ [$Hpkg $Hsess]
  iunfold leaderClient at Hcl
  icases Hcl with ⟨%kv, #HKVf, #HKV⟩
  (try wp_auto)
  ihave #Hcv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  wp_apply v3.wp_WithFirstCreate $$ [$Hcv] as %slf ⟨#Hslf, -⟩
  (try wp_auto)
  iunfold isQueueKV at HKV
  ihave #HG := HKV $$ %ctx %cs %pfx %slf %(withTopM (W64 2) (W64 1)) %lo
  wp_apply HG $$ [Hlt] as %gresp %gerr ⟨Hlt, #Hgres⟩
  · (try iframe Hlt)
    iframe Hctx HctxC Hslf Hlo
    ipureintro
    exact ⟨ownerOp_not_panics pfx, ownerOp_t pfx, ownerOp_exact pfx,
      (ownerOp_rev pfx).2, ownerOp_size Hpl⟩
  iunfold kvGetResultR at Hgres
  icases Hgres with (%Hgne | ⟨%Hgnil, %R, #HgRev, #HRR, %HRle, Hgr⟩)
  · obtain ⟨g, rfl⟩ : ∃ g, gerr = GoInterface.ok g := by
      cases gerr with
      | nil => exact absurd rfl Hgne
      | ok g => exact ⟨g, rfl⟩
    wp_auto
    iapply HΦ
    iframe Hlt
    iright; iright
    ipureintro; exact ⟨rfl, Hgne⟩
  subst Hgnil
  have HoP : (opGetModel pfx (withTopM (W64 2) (W64 1))).isPrefixGet pfx = false :=
    ownerOp_isPrefixGet pfx
  rw [ite_eq_right (c := (opGetModel pfx (withTopM (W64 2) (W64 1))).isPrefixGet pfx = true)
    (by rw [HoP]; simp)]
  have HoR := ownerOp_rev pfx
  have HlR : sint.Z lo ≤ sint.Z R := HRle.1 HoR.2
  unfold getRespRange
  rw [ite_eq_left (show (opGetModel pfx (withTopM (W64 2) (W64 1))).base.rev = W64 0 ∧
      KeyRangeUnder pfx (opGetModel pfx (withTopM (W64 2) (W64 1))).key
        (opGetModel pfx (withTopM (W64 2) (W64 1))).base.rangeEnd from
    ⟨HoR.1, ownerOp_under pfx Hpfx⟩)]
  icases Hgr with ⟨%s', %gsl, %gps, %gkvs, #Hs', %Hwf', #Hgsl, #Hgps, #Hgkvs, %Hgok⟩
  ihave %Hgsl' := ownSlice_len $$ Hgps
  iunfold kvPtrsAt at Hgkvs
  icases Hgkvs with ⟨%Hgl, #Hgkv⟩
  wp_auto
  rcases ownerOp_kvs_cases pfx s' gkvs Hpfx Hwf' Hgok with ⟨rfl, rfl⟩ | ⟨w, rfl, Hlead⟩
  · -- no leader
    have Hlen0 : gsl.len = W64 0 := by
      have : gps.length = 0 := by simpa using Hgl
      rw [this] at Hgsl'; word
    rw [Hlen0]
    ihave Hci : (concurrencyInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hci with ⟨-, -, -, -, ⟨%eNL, #HeNL⟩⟩
    wp_auto
    iapply HΦ
    iframe Hlt
    iright; ileft
    isplitr
    · ipureintro; rfl
    isplitr
    · unfold isPkgErr; iframe HeNL; ipureintro; simp
    iexists R
    iframe HRR Hs'
    ipureintro; exact HlR
  · obtain ⟨kp, rfl⟩ : ∃ kp, gps = [kp] := by
      match gps, Hgl with
      | [kp], _ => exact ⟨kp, rfl⟩
    have Hlen1 : gsl.len ≠ W64 0 := by
      intro h; rw [h] at Hgsl'; simp at Hgsl'; revert Hgsl'; decide
    rw [show decide (gsl.len = W64 0) = false by simpa using Hlen1]
    wp_auto
    ihave #Hkv := Hgkv $$ %0 %kp %w %rfl %rfl
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; rfl
    iexists R, kp, w
    iframe HgRev HRR
    isplitr
    · unfold getRespOneKv; iexists gsl; iframe Hgsl Hgps Hkv
    isplitr
    · unfold leaderKvAt; iexists s'; iframe Hs'; ipureintro; exact Hlead
    ipureintro; exact HlR

end proof

end Perennial.EtcdGrove.concurrency
