/- Lean-first (no Rocq counterpart).

# The kv workload's store under its namespace (etcd-grove#100, 2026-12-19)

With etcd's namespace wrapper (`kvremote.NodeNS`), the kv workload's client machines write the cluster's KV
under the prefix `"ns/"`, and the workload owns the whole KV (no other workload writes keys:
`deployment.Compatible`). The far side's state (`remote`'s `sysState`) is then `kvSysNs γk vw`: the
cluster's KV state `σ` (`etcdKV`), every key of whose current store lies under the namespace (`NsKeys`),
abstracted by `vw` to the Go model's store (the view through the wrapper: the keys under the namespace,
stripped of it).

**The revision reached** (#101 item 8, 2026-12-21: the ordering wrapper's floor): the store also holds the
authority of a monotone counter at `γr`, at the state's revision, so that a revision it has reached
(`revSeen γr n`, persistent) bounds the revision of every later state, compared inside an update of the store
(where the server's KV invariant, and with it `kvRevLbZ`, cannot be opened). Every step of the store raises its
revision or keeps it (`kvOpStep_rev_ge`). The boot gives the store without the counter (`kvSysNs0`), and
`kvSysNs_up` allocates it.

`pendCtx_nsReadAu`: from the pending library's invariant at that store (the orchestrator's share),
the persistent read update of the KV whose result is `NsKeys` at the state it fires at (what
`RunKV`'s read without the wrapper, `outsideNamespace`, needs: `kv.Get.spec`'s update).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NodeUpd
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NsKeys
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Pend

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open EtcdGrove EtcdGrove.etcd_txnlin EtcdGrove.etcd_dist
open go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open Classical

section rev
variable {GF : BundledGFunctors} [AllG GF]

/-- **The kv workload's store has reached revision `n`** (persistent; the ordering wrapper's floor `R`). -/
def revSeen (γr : GName) (n : Int) : IProp GF :=
  iprop(∃ m : Nat, monoNatLbOwn γr m ∗ ⌜n ≤ (m : Int)⌝)

instance revSeen_persistent (γr : GName) (n : Int) : Persistent (revSeen (GF := GF) γr n) := by
  unfold revSeen; infer_instance

/-- **Revision `0` is reached** (the ordering wrapper's first floor). -/
theorem revSeen_0 (γr : GName) : ⊢ |==> revSeen (GF := GF) γr 0 := by
  imod (monoNatLbOwn_0 (GF := GF) γr) with #Hlb
  imodintro
  iunfold revSeen
  iexists 0
  iframe Hlb
  ipureintro; exact Int.le_refl _

/-- **A revision reached bounds the store's** (inside an update of the store). -/
theorem revSeen_le (γr : GName) (n : Int) (r : Nat) :
    ⊢ monoNatAuthOwn (GF := GF) γr 1 r -∗ revSeen γr n -∗ ⌜n ≤ (r : Int)⌝ := by
  iintro Ha #Hs
  iunfold revSeen at Hs
  icases Hs with ⟨%m, #Hlb, %Hm⟩
  ihave %Hle := monoNatLbOwn_valid γr 1 r m $$ Ha Hlb
  ipureintro; have := Hle.2; omega

/-- **The store's revision is reached.** -/
theorem revSeen_get (γr : GName) (r : Nat) :
    ⊢ monoNatAuthOwn (GF := GF) γr 1 r -∗ revSeen γr (r : Int) := by
  iintro Ha
  ihave #Hlb := monoNatLbOwn_get γr 1 r $$ Ha
  iunfold revSeen
  iexists r
  iframe Hlb
  ipureintro; exact Int.le_refl _

/-- **The counter follows a step of the store.** -/
theorem kvSysNs_step (γr : GName) {r r' : Nat} (h : r ≤ r') :
    monoNatAuthOwn (GF := GF) γr 1 r ⊢ |==> monoNatAuthOwn γr 1 r' := by
  iintro Ha
  imod (mono_nat_own_update (GF := GF) r' h) $$ Ha with ⟨Ha, -⟩
  imodintro
  iexact Ha

end rev

section sys
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]

/-- **The far side's state under the namespace, before its revision counter** (the boot's). No lease is
granted and every key-value has lease `0` (invariant `lease-zero`, SCW 11, as `kvSysT`). -/
def kvSysNs0 (γk : KVNames) (vw : KVState → GSt) (st : GSt) : IProp GF :=
  iprop(∃ σ : KVState, etcdKV (Gg := Gg) γk σ ∗ ⌜NsKeys σ ∧ vw σ = st ∧ (σ.leases = [] ∧ leaseZ σ.kvs)⌝)

instance kvSysNs0_timeless (γk : KVNames) (vw : KVState → GSt) (st : GSt) :
    Timeless (kvSysNs0 (Gg := Gg) γk vw st) := by
  unfold kvSysNs0 etcdKV; infer_instance

/-- **The far side's state under the namespace** (see the file header), with the revision counter at `γr`;
of lease-`0` key-values and no lease (invariant `lease-zero`, SCW 11, as `kvSysT`). -/
def kvSysNs (γk : KVNames) (γr : GName) (vw : KVState → GSt) (st : GSt) : IProp GF :=
  iprop(∃ σ : KVState, etcdKV (Gg := Gg) γk σ ∗ monoNatAuthOwn γr 1 σ.rev ∗
    ⌜NsKeys σ ∧ vw σ = st ∧ (σ.leases = [] ∧ leaseZ σ.kvs)⌝)

instance kvSysNs_timeless (γk : KVNames) (γr : GName) (vw : KVState → GSt) (st : GSt) :
    Timeless (kvSysNs (Gg := Gg) γk γr vw st) := by
  unfold kvSysNs etcdKV; infer_instance

/-- **The counter gets its authority** (see the file header). -/
theorem kvSysNs_up (γk : KVNames) (vw : KVState → GSt) (st : GSt) :
    kvSysNs0 (Gg := Gg) γk vw st ⊢ |==> ∃ γr, kvSysNs (Gg := Gg) γk γr vw st := by
  iintro H
  iunfold kvSysNs0 at H
  icases H with ⟨%σ, Hσ, %Hp⟩
  imod (mono_nat_own_alloc (GF := GF) σ.rev) with ⟨%γr, Ha, -⟩
  imodintro
  iexists γr
  iunfold kvSysNs
  iexists σ
  iframe Hσ Ha
  ipureintro; exact Hp

end sys

/-- **A step of the store keeps or raises its revision.** -/
theorem kvOpStep_rev_ge (op : KVOp) (σ : KVState) : σ.rev ≤ (kvOpStep op σ).rev := by
  have hc : ∀ cs, σ.rev ≤ (σ.commit cs).rev := fun cs => by
    by_cases h : cs = []
    · subst h; rw [KVState.commit_nil]; omega
    · rw [KVState.commit_rev σ cs h]; omega
  cases op with
  | put o => simp only [kvOpStep]; split; · omega
             split; · omega
             exact hc _
  | range o => simp only [kvOpStep]; omega
  | deleteRange o => exact hc _
  | txn t => simp only [kvOpStep]; split; · exact hc _
             omega
  | leaseGrant id ttl => simp only [kvOpStep]; split; · simp only [KVState.rev]; omega
                         omega
  | leaseRevoke id => simp only [kvOpStep]; split; · have := hc (revokeChanges σ.kvs id)
                                                     simp only [KVState.rev] at this ⊢; omega
                      omega

/-- The pending library's invariant is outside the server's invariants a KV update may have open. -/
theorem pendCtxN_kvMask : (↑pendCtxN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN := by
  rw [← kvEop_mask]
  intro p hp
  have h0 := nclose_subseteq pendN "ctx" p hp
  have h1 := nclose_subseteq (nroot.@"remote") "pend" p h0
  simp only [kvEop, CoPset.in_diff, CoPset.in_union, not_or]
  refine ⟨CoPset.mem_full, ?_, ?_⟩
  · intro h
    exact ndot_ne_disjoint nroot (show "remote" ≠ "raft_commit" by decide) p ⟨h1, h⟩
  · intro h
    exact ndot_ne_disjoint nroot (show "remote" ≠ "server_kv" by decide) p ⟨h1, h⟩

section read
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The read update of a namespaced store** (see the file header): the pending library's invariant
at the store `kvRG G (kvSysNs γk vw) kvEop` gives the persistent read update of `γk` whose result is
`NsKeys` at the state it fires at. -/
theorem pendCtx_nsReadAu (G : InM → Prop) (γk : KVNames) (γr : GName) (vw : KVState → GSt)
    (F : lintest.LinFam GF (linkv.PSet GSt InM)) (γ : PendNames) :
    pendCtx (Gg := hG.goose_globalGS) (kvRG (GF := GF) G (kvSysNs (Gg := hG.goose_globalGS) γk γr vw) kvEop)
        F γ ⊢
      kvReadAu γk (fun σ => iprop(⌜NsKeys σ⌝)) := by
  have Hm := pendCtxN_kvMask
  iintro #Hinv
  iunfold kvReadAu
  iunfold kvAu
  iintro !>
  iauintro
  unfold atomic_acc
  iunfold pendCtx at Hinv
  iinv Hinv with >Hb Hclose
  iunfold pendBody at Hb
  icases Hb with ⟨%h, %s, %st, %M, %nx, Hv, Hs, Hmap, %Hok⟩
  isimp only [kvRG] at Hs
  icases Hs with ⟨Hsys, %Hg⟩
  iunfold kvSysNs at Hsys
  icases Hsys with ⟨%σ, Hσ, Hrv, %Hns⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hmask with -
    imod Hclose $$ [Hv Hσ Hrv Hmap] with -
    · inext
      unfold pendBody
      iexists h, s, st, M, nx
      iframe Hv Hmap
      isplitl [Hσ Hrv]
      · simp only [kvRG]
        isplitl [Hσ Hrv]
        · iunfold kvSysNs
          iexists σ
          iframe Hσ Hrv
          ipureintro; exact Hns
        · ipureintro; exact Hg
      ipureintro; exact Hok
    imodintro
    itrivial
  · iintro ⟨Hσ, %Hroom⟩
    imod Hmask with -
    imod Hclose $$ [Hv Hσ Hrv Hmap] with -
    · inext
      unfold pendBody
      iexists h, s, st, M, nx
      iframe Hv Hmap
      isplitl [Hσ Hrv]
      · simp only [kvRG]
        isplitl [Hσ Hrv]
        · iunfold kvSysNs
          iexists σ
          iframe Hσ Hrv
          ipureintro; exact Hns
        · ipureintro; exact Hg
      ipureintro; exact Hok
    imodintro
    iintro !>
    ipureintro; exact Hns.1

end read

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
