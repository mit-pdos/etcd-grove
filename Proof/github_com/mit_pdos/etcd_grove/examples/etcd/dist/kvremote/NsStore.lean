/- Lean-first (no Rocq counterpart).

# The kv workload's store under its namespace (etcd-grove#100, 2026-12-19)

With etcd's namespace wrapper (`kvremote.NodeNS`), the kv workload's client machines write the cluster's KV
under the prefix `"ns/"`, and the workload owns the whole KV (no other workload writes keys:
`deployment.Compatible`). The far side's state (`remote`'s `sysState`) is then `kvSysNs γk vw`: the
cluster's KV state `σ` (`etcdKV`), every key of whose current store lies under the namespace (`NsKeys`),
abstracted by `vw` to the Go model's store (the view through the wrapper: the keys under the namespace,
stripped of it).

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

section sys
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]

/-- **The far side's state under the namespace** (see the file header). -/
def kvSysNs (γk : KVNames) (vw : KVState → GSt) (st : GSt) : IProp GF :=
  iprop(∃ σ : KVState, etcdKV (Gg := Gg) γk σ ∗ ⌜NsKeys σ ∧ vw σ = st⌝)

instance kvSysNs_timeless (γk : KVNames) (vw : KVState → GSt) (st : GSt) :
    Timeless (kvSysNs (Gg := Gg) γk vw st) := by
  unfold kvSysNs etcdKV; infer_instance

end sys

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
theorem pendCtx_nsReadAu (G : InM → Prop) (γk : KVNames) (vw : KVState → GSt)
    (F : lintest.LinFam GF (linkv.PSet GSt InM)) (γ : PendNames) :
    pendCtx (Gg := hG.goose_globalGS) (kvRG (GF := GF) G (kvSysNs (Gg := hG.goose_globalGS) γk vw) kvEop)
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
  icases Hsys with ⟨%σ, Hσ, %Hns⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hmask with -
    imod Hclose $$ [Hv Hσ Hmap] with -
    · inext
      unfold pendBody
      iexists h, s, st, M, nx
      iframe Hv Hmap
      isplitl [Hσ]
      · simp only [kvRG]
        isplitl [Hσ]
        · iunfold kvSysNs
          iexists σ
          iframe Hσ
          ipureintro; exact Hns
        · ipureintro; exact Hg
      ipureintro; exact Hok
    imodintro
    itrivial
  · iintro ⟨Hσ, %Hroom⟩
    imod Hmask with -
    imod Hclose $$ [Hv Hσ Hmap] with -
    · inext
      unfold pendBody
      iexists h, s, st, M, nx
      iframe Hv Hmap
      isplitl [Hσ]
      · simp only [kvRG]
        isplitl [Hσ]
        · iunfold kvSysNs
          iexists σ
          iframe Hσ
          ipureintro; exact Hns
        · ipureintro; exact Hg
      ipureintro; exact Hok
    imodintro
    iintro !>
    ipureintro; exact Hns.1

end read

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
