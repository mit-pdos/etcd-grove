/- Lean-first (no Rocq counterpart).

# Where the health workload's `healthRevUpd` comes from (#102 item 9)

`RunHealth` runs beside the deployment's other workloads, whose invariant keeps the clients' half of the KV
(`etcdKV`), so the read update that says the revision only grows (`healthRevUpd`, `HealthDefs.lean`) comes out of that
invariant: `healthRevUpd_of_acc`, from its half of the KV (`kvHalfAcc`) with a bound of the revision that only grows.
Instances: the shared half (`healthRevUpd_of_half`; beside the lease workloads and watch), and that of putget, durable and compact
(`healthRevUpd_of_pfx`). The kv workload's and the cache's are in `HealthRevStore.lean`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.HealthDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPfxDist
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseReqOn

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist

section global
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The KV's half can be taken out of what the client machines share**, with `P σ` of its state `σ`, and put back. -/
def kvHalfAcc (γk : KVNames) (P : KVState → IProp GF) : IProp GF :=
  iprop(□ |={(⊤ \ ↑srvRaftN) \ ↑kvN, ∅}=> ∃ σ : KVState, etcdKV γk σ ∗ P σ ∗
    (etcdKV γk σ ∗ P σ ={∅, (⊤ \ ↑srvRaftN) \ ↑kvN}=∗ True))

instance kvHalfAcc_persistent (γk : KVNames) (P : KVState → IProp GF) : Persistent (kvHalfAcc (GF := GF) γk P) := by
  unfold kvHalfAcc; infer_instance

/-- A read update out of it: its result is what `P` says of the state, given a persistent `R`. -/
theorem kvReadAu_of_acc (γk : KVNames) (P : KVState → IProp GF) (R : IProp GF) [Persistent R]
    (Q : KVState → IProp GF) [∀ σ, Persistent (Q σ)] (h : ∀ σ, R ∗ P σ ⊢ Q σ) :
    kvHalfAcc γk P ∗ R ⊢ kvReadAu γk Q := by
  iintro ⟨#Hacc, #HR⟩
  iunfold kvReadAu
  iunfold kvAu
  iintro !>
  iauintro
  unfold atomic_acc
  iunfold kvHalfAcc at Hacc
  icases Hacc with #Hacc
  imod Hacc with ⟨%σ, Hσ, HP, Hclose⟩
  imodintro
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hclose $$ [$Hσ $HP] with -
    imodintro
    itrivial
  · iintro ⟨Hσ, -⟩
    ihave #HQ := h σ $$ [$HR $HP]
    imod Hclose $$ [$Hσ $HP] with -
    imodintro
    iintro !>
    iexact HQ

/-- **The revision only grows**, if `P` leaves a persistent `Lb` of its state that bounds every later one's revision. -/
theorem healthRevUpd_of_acc (γk : KVNames) (P Lb : KVState → IProp GF) [∀ σ, Persistent (Lb σ)]
    (hlb : ∀ σ, P σ ⊢ Lb σ) (hle : ∀ σ σ', Lb σ ∗ P σ' ⊢ ⌜σ.rev ≤ σ'.rev⌝) :
    kvHalfAcc γk P ⊢ healthRevUpd γk := by
  iintro #Hacc
  unfold healthRevUpd
  iapply (kvReadAu_of_acc γk P (kvHalfAcc γk P) (fun σ => healthEntry γk σ.rev) ?_)
  · intro σ
    iintro ⟨#Ha, HP⟩
    ihave #Hl := hlb σ $$ HP
    iunfold healthEntry
    iright
    iapply (kvReadAu_of_acc γk P (Lb σ) (fun σ' => iprop(⌜σ.rev ≤ σ'.rev⌝)) (hle σ))
    iframe #
  iframe #

/-- An invariant that keeps the KV's half gives it out. -/
theorem kvHalfAcc_of_inv (γk : KVNames) (N : Namespace) (hN : (↑N : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN)
    (P : KVState → IProp GF) [∀ σ, Timeless (P σ)] :
    inv N iprop(∃ σ : KVState, etcdKV γk σ ∗ P σ) ⊢ kvHalfAcc (GF := GF) γk P := by
  iintro #Hinv
  iunfold kvHalfAcc
  iintro !>
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ, Hσ, HP⟩
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists σ
  iframe Hσ HP
  iintro ⟨Hσ, HP⟩
  imod Hmask with -
  imod Hclose $$ [Hσ HP] with -
  · inext; iexists σ; iframe Hσ HP
  imodintro
  itrivial

/-- **The clients' half of the KV, shared from the start** (`kvHalfAt`: beside the lease workloads and beside watch). -/
theorem healthRevUpd_of_half (γk : KVNames) (γs : GName) : kvHalfAt (GF := GF) γk γs ⊢ healthRevUpd γk := by
  iintro #H
  iunfold kvHalfAt at H
  icases H with ⟨%γm, #Hinv⟩
  iapply (healthRevUpd_of_acc γk (fun σ => iprop(ghostVar γs (1 : Qp).half σ ∗ monoNatAuthOwn γm 1 σ.rev))
    (fun σ => monoNatLbOwn γm σ.rev) (fun σ => ?_) (fun σ σ' => ?_))
  · iintro ⟨-, Ha⟩
    iapply monoNatLbOwn_get γm 1 σ.rev $$ Ha
  · iintro ⟨#Hl, -, Ha⟩
    ihave %h := monoNatLbOwn_valid γm 1 σ'.rev σ.rev $$ Ha Hl
    ipureintro; exact h.2
  iapply (kvHalfAcc_of_inv γk kvHalfN kvHalfN_mask
    (fun σ => iprop(ghostVar γs (1 : Qp).half σ ∗ monoNatAuthOwn γm 1 σ.rev)))
  iexact Hinv

/-- The granting lease workloads' invariant. -/
theorem healthRevUpd_of_halfInv (γk : KVNames) : kvHalfInv (GF := GF) γk ⊢ healthRevUpd γk := by
  iintro #H
  iunfold kvHalfInv at H
  icases H with ⟨%γs, #Hh, -⟩
  iapply healthRevUpd_of_half γk γs
  iexact Hh

/-- **The KV shared by key prefixes** (`kvPfxH`: putget's, durable's and compact's), whose invariant keeps the whole
history of its changes. -/
theorem healthRevUpd_of_pfx (γk : KVNames) (p : GoString) (γ : GName) (okp : mvcc.Change → Prop) (γh : GName)
    (σ₀ : KVState) : kvPfxH (GF := GF) γk p γ okp γh σ₀ ⊢ healthRevUpd γk := by
  iintro #H
  iunfold kvPfxH at H
  icases H with ⟨%ps, %qs, %i, %ok, -, #Hinv⟩
  iunfold kvPfxInv at Hinv
  iapply (healthRevUpd_of_acc γk (fun σ => iprop(([∗list] _k ↦ e ∈ ps, ghostVar e.2 (1 : Qp).half (pfxView e.1 σ)) ∗
      ([∗list] _k ↦ e ∈ qs, ghostVar e.2 (1 : Qp).half (pfxVH e.1 σ)) ∗
      monoListAuthOwn γh 1 σ.changes ∗ ⌜KVExt σ₀ σ ∧ ∀ e ∈ ps ++ qs, PfxChOk e.1 (ok e.1) σ.changes⌝))
    (fun σ => iprop(monoListLbOwn γh σ.changes ∗ ⌜KVExt σ₀ σ⌝)) (fun σ => ?_) (fun σ σ' => ?_))
  · iintro ⟨-, -, Hh, %hσ⟩
    ihave #Hl := monoListLbOwn_get γh 1 σ.changes $$ Hh
    iframe Hl
    ipureintro; exact hσ.1
  · iintro ⟨⟨#Hl, %h⟩, -, -, Hh, %h'⟩
    ihave %hp := mono_list_auth_lb_valid (GF := GF) γh 1 σ'.changes σ.changes $$ Hh Hl
    ipureintro
    rw [h.rev_eq, h'.1.rev_eq]
    exact Nat.add_le_add_left hp.2.length_le _
  iapply (kvHalfAcc_of_inv γk kvShareN (Std.LawfulSet.subset_trans (nclose_subseteq _ _) client.kvClientN_mask))
  iexact Hinv

end global

end etcd_dist_client
end EtcdGrove
end Perennial
