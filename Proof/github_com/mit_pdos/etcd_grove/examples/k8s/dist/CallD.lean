/-
Lean-first (no Rocq counterpart).
# k8s-dist K8-17: what the driver's `call` needs on the shared KV
`Calls.lean`'s `callPre` hands the store the in-process updates (`k8sAu1`, `k8sAuRW`), whose atomic
precondition gives the store `kvWf c σ ∗ kvSeen c.γh σ` at etcd's state `σ`. On the shared KV those facts exist
only after the store's catch-up, inside the share's step (K8-11), so the dist updates (`createD_au`, `rwD_au`,
`pendD_au1`, `pendD_rw`) are already the client's update of etcd at the store's transaction `op`
(`kvOpAu1`), for every `op` with `k8sAu1_kvAu1`'s premises plus the share's (`PfxLocal regP`, `okS` of its
changes). Here:
- `k8sAu1D`, `k8sAuRWD`: those families, the store choosing `op` (and, for a write that may decline, its `ok`,
  `hand`, `A`), as `k8sAu1_kvAu1`/`k8sAuRW_kvAu1` instantiate the in-process ones;
- `callPreD`: `callPre` with them (a `Get`'s reads unchanged: `kvReadAu` already is the share's);
- `createD_k8sAu1D`, `pendD_k8sAu1D`, `rwD_k8sAuRWD`, `pendD_k8sAuRWD`: K8-4's firings into the families;
- `getD_maker` (`get_maker`): the maker of a `Get`'s read updates, from `getD_read_au`.
`callD.spec` (`Spec/.../k8s/etcd3/callD.lean`) is `call.spec` over `callPreD`; its proof needs the store's write
specs (`store__{Create,Delete,GuaranteedUpdate}`) over the families (next step of K8-4/K8-7).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreListCase
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreRW
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.PfxTxn
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.RWLaws

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode k8s k8s_etcd3
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj item)
open go_etcd_io.etcd.server.v3.etcdserver

section defs

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- What a store's transaction `op` must be for the share to take it (`createD_au`'s premises on `op`):
a KV operation local to `/registry/`, whose changes `okS` admits, with the store's keys and one change. -/
def OpOkD (c : StoreCfg GF DObj) (okS : mvcc.Change → Prop) (op : KVOp) : Prop :=
  op.isKV ∧ etcd_dist.PfxLocal regP (kvOpStep op) ∧
    (∀ σ new, (kvOpStep op σ).changes = σ.changes ++ new → ∀ cs ∈ new, ∀ ch ∈ cs, okS ch) ∧
    (∀ σ, kvWf c σ → KeysIn c.pfx σ (kvOpStep op σ)) ∧ (∀ σ, kvWf c σ → KvOne σ (kvOpStep op σ))

/-- **A write's one-shot update on the shared KV** (`k8sAu1`, after `k8sAu1_kvAu1`): for the store's
transaction `op` whose step is the model's `step`, the client's update of etcd at `op`, telling the store its
facts at the state it fired at (`k8sAu1_kvAu1`'s). -/
def k8sAu1D (γk : KVNames) (c : StoreCfg GF DObj) (okS : mvcc.Change → Prop) (step : KSt DObj → KSt DObj)
    (Φ : KVState → IProp GF) : IProp GF :=
  iprop(∀ op : KVOp, ⌜OpOkD c okS op ∧ StepOk c op step⌝ -∗
    kvOpAu1 γk op (fun σ => iprop(Φ σ ∗ ⌜kvWf c σ ∧ σ.rev + 2 < 2 ^ 63⌝ ∗ kvSeen c.γh σ)))

/-- The condition `k8sAuRW_kvAu1` asks of a write that may decline. -/
def RWOkD (c : StoreCfg GF DObj) (step : KSt DObj → KSt DObj) (op : KVOp) (ok hand : KVState → Bool)
    (A : KVState → Prop) : Prop :=
  ∀ σ, kvWf c σ → σ.rev + 2 < 2 ^ 63 → A σ →
    (ok σ = true → kvWf c (kvOpStep op σ) ∧ c.abs (kvOpStep op σ) = step (c.abs σ)) ∧
    (ok σ = false → kvOpStep op σ = σ ∧ (hand σ = true → step (c.abs σ) = c.abs σ))

/-- **A write's update that may decline, on the shared KV** (`k8sAuRW`, after `k8sAuRW_kvAu1`): for the
store's transaction `op`, its success `ok`, its read-like answer `hand` and what its history tells `A`, the
client's one-shot update of etcd at `op`, given the token `W`, and the read law `rwHandAu` (K8-21: a read
that tells the store its facts, `rdFacts`, and may take `W` at its commit), both at `rwMask` (K8-19: the store fires them inside its own invariant, `rwInv` at
`k8sN`, as `k8sAuRW` at `b = true` and `b = false`); persistent. -/
def k8sAuRWD (γk : KVNames) (c : StoreCfg GF DObj) (okS : mvcc.Change → Prop) (step : KSt DObj → KSt DObj)
    (W : IProp GF) (Φ : KVState → IProp GF) : IProp GF :=
  iprop((□ ∀ (op : KVOp) (ok hand : KVState → Bool) (A : KVState → Prop),
    ⌜OpOkD c okS op ∧ RWOkD c step op ok hand A⌝ -∗ □ (∀ σ, kvSeen c.γh σ -∗ ⌜A σ⌝) -∗
      □ (W -∗ kvOpAu1RW γk op (fun σ => iprop(
        (if ok σ || hand σ then Φ σ else W) ∗ rdFacts c σ ∗ ⌜A σ⌝)))) ∗
    rwHandAu γk c step W Φ)

instance k8sAuRWD_persistent (γk : KVNames) (c : StoreCfg GF DObj) (okS : mvcc.Change → Prop)
    (step : KSt DObj → KSt DObj) (W : IProp GF) (Φ : KVState → IProp GF) :
    Persistent (k8sAuRWD γk c okS step W Φ) := by
  unfold k8sAuRWD; infer_instance

/-- **What `call` needs on the shared KV** (`callPre` over `k8sAu1D`, `k8sAuRWD`). -/
def callPreD (c : StoreCfg GF DObj) (okS : mvcc.Change → Prop) (eD eU : GoInterface) (x : Input)
    (W : IProp GF) (Φ : KVState → IProp GF) (Q : w64 → w64 → KVState → IProp GF) : IProp GF :=
  if x.Kind' = W64 0 then iprop([∧list] sv ∈ c.K.kvs, k8sAu1D sv c okS (createStep x) Φ)
  else if x.Kind' = W64 1 then
    iprop(W ∗ [∗list] sv ∈ c.K.kvs,
      k8sAuRWD sv c okS (delStep (mkeyL x.Key') (preD x) (rejD eD x.HasReject' x.Reject')) W Φ)
  else if x.Kind' = W64 2 then
    iprop(W ∗ [∗list] sv ∈ c.K.kvs,
      k8sAuRWD sv c okS (updStep (mkeyL x.Key') x.IgnoreNotFound' dzero (preD x) (updD eU x)) W Φ)
  else iprop(∀ R m, |==> □ [∧list] sv ∈ c.K.kvs,
    ⌜Q R m = fun _ => iprop(True)⌝ ∨ kvReadAu sv (Q R m))

/-- `callPreD` is `callPreG` at the dist families. -/
theorem callPreD_eq (c : StoreCfg GF DObj) (okS : mvcc.Change → Prop) (eD eU : GoInterface) (x : Input)
    (W : IProp GF) (Φ : KVState → IProp GF) (Q : w64 → w64 → KVState → IProp GF) :
    callPreD c okS eD eU x W Φ Q = callPreG c x W Q (fun sv => k8sAu1D sv c okS (createStep x) Φ)
      (fun sv => k8sAuRWD sv c okS (delStep (mkeyL x.Key') (preD x) (rejD eD x.HasReject' x.Reject')) W Φ)
      (fun sv => k8sAuRWD sv c okS
        (updStep (mkeyL x.Key') x.IgnoreNotFound' dzero (preD x) (updD eU x)) W Φ) := rfl

/-- **`store.CreateG.spec`'s law for the family** (K8-18b): at the store's transaction (`OptimisticPut` of a
key under `/registry/` and an encoding of the object), `k8sAu1D` is the client's update of etcd there, given
that the share admits every change (`hokS`: the share of `/registry/` has no discipline, `etcd_dist.pfxOk`). -/
theorem k8sAu1D_optPut (γk : KVNames) (c : StoreCfg GF DObj) (okS : mvcc.Change → Prop)
    (hokS : ∀ ch, okS ch) (step : KSt DObj → KSt DObj) (k v : GoString) (hreg : regP <+: k)
    (hpfx : c.pfx <+: k) (hst : StepOk c (.txn (kubernetes.optPutTxn k v (W64 0) false)) step)
    (Φ : KVState → IProp GF) :
    k8sAu1D γk c okS step Φ ⊢
      kvOpAu1 γk (.txn (kubernetes.optPutTxn k v (W64 0) false))
        (fun σ => iprop(Φ σ ∗ ⌜kvWf c σ ∧ σ.rev + 2 < 2 ^ 63⌝ ∗ kvSeen c.γh σ)) := by
  iintro H
  iunfold k8sAu1D at H
  iapply H
  ipureintro
  refine ⟨⟨trivial, ?_, fun _ _ _ _ _ _ _ => hokS _,
    fun σ hw => keysIn_optPut _ _ _ _ _ hpfx σ hw.1, fun σ _ => kvOne_optPut _ _ _ _ σ⟩, hst⟩
  apply etcd_dist.pfxLocal_txnOf
  intro op hop
  simp only [List.mem_append, List.mem_singleton, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil,
    or_false] at hop
  subst hop
  exact hreg

/-- **A `Create`'s firing is the family's** (`createD_au`). -/
theorem createD_k8sAu1D (γ : KNames) (c : StoreCfg GF DObj) (hc : CfgD c) (g0 : HSt) (γk : KVNames)
    (γs γsh : GName) (okS : mvcc.Change → Prop) (σ₀ : KVState) (l0 : List (List mvcc.Change))
    (eD eU : GoInterface) (x : Input) (hx : InOk x) (hval : x.Val'.length ≤ 2 ^ 20) (hk : x.Kind' = W64 0)
    (Φ : val → IProp GF) :
    etcd_dist.kvPfxHP γk regP γs okS γsh σ₀ ∗ kInvD γ c g0 γs γsh σ₀ ∗ monoListLbOwn γsh l0 ∗ ⧗ 1 ∗
      linUD γ g0 (boxIn x) Φ ⊢
    k8sAu1D γk c okS (createStep x) (fun σ =>
      iprop(contAt g0 x (kStep eD eU x (c.abs σ)).2 Φ ∗ ansOk c (kStep eD eU x (c.abs σ)).2 ∗
        ⌜OutRevsBelow (2 ^ 61) x (kStep eD eU x (c.abs σ)).2⌝)) := by
  iintro H
  iunfold k8sAu1D
  iintro %op %hop
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hop
  unfold kvOpAu1 kvAu1
  iapply (createD_au γ c hc g0 γk γs γsh okS σ₀ l0 eD eU x hx hval hk op h1 h2 h3 h6 h4 h5 Φ)
  iexact H

/-- **A pending `Create`'s late firing is the family's** (`pendD_au1`). -/
theorem pendD_k8sAu1D (γ : KNames) (c : StoreCfg GF DObj) (hc : CfgD c) (g0 : HSt) (γk : KVNames)
    (γs γsh : GName) (okS : mvcc.Change → Prop) (σ₀ : KVState) (l0 : List (List mvcc.Change))
    (eD eU : GoInterface) (n : Nat) (x : Input) (hk : x.Kind' = W64 0) :
    etcd_dist.kvPfxHP γk regP γs okS γsh σ₀ ∗ kInvD γ c g0 γs γsh σ₀ ∗ monoListLbOwn γsh l0 ∗ ⧗ 1 ∗
      pendTok γ n x ⊢
    k8sAu1D γk c okS (createStep x) (fun _ => iprop(True)) := by
  iintro H
  iunfold k8sAu1D
  iintro %op %hop
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hop
  unfold kvOpAu1 kvAu1
  iapply (pendD_au1 γ c hc g0 γk γs γsh okS σ₀ l0 eD eU n x hk op h1 h2 h3 h6 h4 h5)
  iexact H

/-- **The plain read's step** (`plainLD_read_au` at `rwMask`): the store catches up and learns its facts at the
state read (`rdFacts`). -/
theorem rwD_readCb (γ : KNames) (c : StoreCfg GF DObj) (hc : CfgD c) (g0 : HSt)
    (γsh : GName) (okS : mvcc.Change → Prop) (σ₀ : KVState) (l0 : List (List mvcc.Change)) (σ : KVState) :
    ⌜l0 <+: σ.changes ∧ etcd_dist.KVExt σ₀ σ ∧ etcd_dist.PfxChOk regP okS σ.changes ∧ kvRoom σ⌝ -∗
      monoListAuthOwn γsh 1 σ.changes -∗ kInvDV γ c g0 γsh σ₀ (etcd_dist.pfxVH regP σ) -∗ |={kvPfxCbRW}=>
      (monoListAuthOwn γsh 1 σ.changes ∗ kInvDV γ c g0 γsh σ₀ (etcd_dist.pfxVH regP σ) ∗ □ rdFacts c σ) := by
  iintro %Hpre Ha HW
  obtain ⟨-, he, -, hroom⟩ := Hpre
  have hrb : RevBoundD σ := by unfold RevBoundD; unfold kvRoom at hroom; omega
  imod (kInvDV_catchup γ c hc g0 γsh he hrb) $$ [Ha HW] with ⟨Ha, %σc, %hs, H⟩
  · iframe
  iunfold kInvDW at H
  icases H with ⟨%h, %S, %M, %nx, Hh, HM, Hr, Hs, %Hpure⟩
  obtain ⟨hel, hrun, hok⟩ := Hpure
  ihave ⟨Hs, #Hseen⟩ := histOwn_seen c σc $$ Hs
  ihave HW : kInvDW γ c g0 σ₀ σc $$ [Hh HM Hr Hs]
  · iunfold kInvDW
    iexists h, S, M, nx
    iframe
    ipureintro; exact ⟨hel, hrun, hok⟩
  ihave ⟨Ha, HW⟩ := kInvDV_of_sameL γ c g0 γsh (1 : Qp) hs $$ [Ha HW]
  · iframe
  imodintro
  iframe Ha HW
  imodintro
  unfold rdFacts
  isplitr
  · ipureintro; exact ⟨(kvWf_sameL c hs).1 hok.wf, kvRoom_two hroom⟩
  rw [← kvSeen_sameL c.γh hs]
  iexact Hseen


/-- **`etcd_dist.kvPfxP_readAuHET` at `rwMask`.** -/
theorem kvPfxP_readAuHTRW (γk : KVNames) (p : GoString) (γ' : GName) (okp : mvcc.Change → Prop) (γh : GName)
    (σ₀ : KVState) (s : String) (hs : s ≠ "share")
    (W : etcd_dist.PfxV → IProp GF) [hW : ∀ v, Timeless (W v)] (l0 : List (List mvcc.Change))
    (T : Bool → KVState → IProp GF) (Q : Bool → KVState → IProp GF) :
    etcd_dist.kvPfxHP γk p γ' okp γh σ₀ ∗
      inv (client.kvClientN .@ s) iprop(∃ v, ghostVar γ' (1 : Qp).half v ∗ W v) ∗
      monoListLbOwn γh l0 ∗
      □ (∀ b σ, ⌜l0 <+: σ.changes ∧ etcd_dist.KVExt σ₀ σ ∧ etcd_dist.PfxChOk p okp σ.changes ∧ kvRoom σ ∧
          σ.rev - σ₀.rev < receiptBound GF⌝ -∗
        monoListAuthOwn γh 1 σ.changes -∗ W (etcd_dist.pfxVH p σ) -∗ T b σ -∗ |={kvPfxCbRW}=>
          (monoListAuthOwn γh 1 σ.changes ∗ W (etcd_dist.pfxVH p σ) ∗ Q b σ)) ⊢
    □ AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ rwMask, ∅
      <{ ∀∀ (b : Bool), etcdKV γk σ ∗ ⌜kvRoom σ⌝ ∗ T b σ, COMM Q b σ }> :=
  etcd_dist.kvPfxP_readAuHET rwMask rwMask_client γk p γ' okp γh σ₀ s hs W l0 T Q

/-- **The read law of `k8sAuRWD`** (K8-21, `rwHandAu`), from the step at the linearization of a call whose
step is the identity at the state read (`hand`): `b = false` is the plain read (`rwD_readCb`), `b = true`
takes the caller's token `W` and linearizes there. -/
theorem rwD_hand (γ : KNames) (c : StoreCfg GF DObj) (hc : CfgD c) (g0 : HSt) (γk : KVNames)
    (γs γsh : GName) (okS : mvcc.Change → Prop) (σ₀ : KVState) (l0 : List (List mvcc.Change))
    (step : KSt DObj → KSt DObj) (W : IProp GF) (Φ : KVState → IProp GF) :
    etcd_dist.kvPfxHP γk regP γs okS γsh σ₀ ∗ kInvD γ c g0 γs γsh σ₀ ∗ monoListLbOwn γsh l0 ∗
      □ (∀ σ, ⌜l0 <+: σ.changes ∧ etcd_dist.KVExt σ₀ σ ∧ etcd_dist.PfxChOk regP okS σ.changes ∧ kvRoom σ ∧
          σ.rev + 1 ≤ 2 ^ 61⌝ -∗
      monoListAuthOwn γsh 1 σ.changes -∗ kInvDV γ c g0 γsh σ₀ (etcd_dist.pfxVH regP σ) -∗
        W -∗ ⌜kvWf c σ → step (c.abs σ) = c.abs σ⌝ -∗ |={kvPfxCbRW}=>
          (monoListAuthOwn γsh 1 σ.changes ∗ kInvDV γ c g0 γsh σ₀ (etcd_dist.pfxVH regP σ) ∗ Φ σ ∗ rdFacts c σ)) ⊢
    rwHandAu γk c step W Φ := by
  unfold kInvD drvDInvN kInvDBody rwHandAu
  iintro ⟨#Hpfx, ⟨#Hinv, %HbD⟩, #Hl0, #Hh⟩
  iapply (kvPfxP_readAuHTRW γk regP γs okS γsh σ₀ "k8s" (by decide) (kInvDV γ c g0 γsh σ₀) l0
    (fun b σ => if b then iprop(W ∗ ⌜kvWf c σ → step (c.abs σ) = c.abs σ⌝) else iprop(True))
    (fun b σ => iprop(rdFacts c σ ∗ (if b then Φ σ else iprop(True)))))
  isplitl []
  · iexact Hpfx
  isplitl []
  · iexact Hinv
  isplitl []
  · iexact Hl0
  iintro !> %b %σ %Hpre5 Ha HW HT
  have Hpre := And.intro Hpre5.1 (And.intro Hpre5.2.1 (And.intro Hpre5.2.2.1 Hpre5.2.2.2.1))
  have Hpre' : l0 <+: σ.changes ∧ etcd_dist.KVExt σ₀ σ ∧ etcd_dist.PfxChOk regP okS σ.changes ∧ kvRoom σ ∧
      σ.rev + 1 ≤ 2 ^ 61 := ⟨Hpre5.1, Hpre5.2.1, Hpre5.2.2.1, Hpre5.2.2.2.1, by have := Hpre5.2.2.2.2; omega⟩
  cases b
  · imod (rwD_readCb γ c hc g0 γsh okS σ₀ l0 σ) $$ %Hpre Ha HW with ⟨Ha, HW, #Hr⟩
    imodintro
    iframe Ha HW Hr
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  · isimp only [↓reduceIte] at HT
    icases HT with ⟨HW', %Hid⟩
    imod Hh $$ %σ %Hpre' Ha HW HW' %Hid with ⟨Ha, HW, HΦ, Hr⟩
    imodintro
    simp only [↓reduceIte]
    iframe Ha HW HΦ Hr

/-- **Whether a call's step is the identity at a well-formed state** (the hand of `rwD_handCb`). -/
def handD (c : StoreCfg GF DObj) (step : KSt DObj → KSt DObj) (σ : KVState) : Bool :=
  @decide (kvWf c σ → step (c.abs σ) = c.abs σ) (Classical.propDecidable _)

theorem handD_eq (c : StoreCfg GF DObj) (step : KSt DObj → KSt DObj) (σ : KVState) :
    handD c step σ = true ↔ (kvWf c σ → step (c.abs σ) = c.abs σ) := by
  unfold handD; exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- **`rwD_hand`'s step for a `Delete` or `GuaranteedUpdate`** (`rwD_cb` at the identity: the call is linearized
at the state read, its token kept in the call's invariant). -/
theorem rwD_handCb (γ : KNames) (c : StoreCfg GF DObj) (hc : CfgD c) (g0 : HSt)
    (γsh : GName) (okS : mvcc.Change → Prop) (σ₀ : KVState) (l0 : List (List mvcc.Change))
    (eD eU : GoInterface) (x : Input) (hx : InOk x) (hval : x.Val'.length ≤ 2 ^ 20)
    (hk : x.Kind' = W64 1 ∨ x.Kind' = W64 2) (step : KSt DObj → KSt DObj)
    (hstep : ∀ ks, step ks = (kStep eD eU x ks).1) (γt : GName) (Φ : val → IProp GF) :
    rwCallD γ g0 γt x Φ ⊢
    □ (∀ σ, ⌜l0 <+: σ.changes ∧ etcd_dist.KVExt σ₀ σ ∧ etcd_dist.PfxChOk regP okS σ.changes ∧ kvRoom σ ∧
          σ.rev + 1 ≤ 2 ^ 61⌝ -∗
      monoListAuthOwn γsh 1 σ.changes -∗ kInvDV γ c g0 γsh σ₀ (etcd_dist.pfxVH regP σ) -∗
        dghostVar γt (DFrac.own 1) () -∗ ⌜kvWf c σ → step (c.abs σ) = c.abs σ⌝ -∗ |={kvPfxCbRW}=>
          (monoListAuthOwn γsh 1 σ.changes ∗ kInvDV γ c g0 γsh σ₀ (etcd_dist.pfxVH regP σ) ∗
            (contAt g0 x (kStep eD eU x (c.abs σ)).2 Φ ∗ ansOk c (kStep eD eU x (c.abs σ)).2 ∗
              ⌜OutRevsBelow (2 ^ 61) x (kStep eD eU x (c.abs σ)).2⌝) ∗
            rdFacts c σ)) := by
  iintro #Hc
  iintro !> %σ %Hpre Ha HW Htok %Hid
  have h : ∀ σ, kvWf c σ → σ.rev + 2 < 2 ^ 63 → (fun _ => True) σ →
      ((fun _ => false) σ = true → kvWf c (id σ) ∧ c.abs (id σ) = (kStep eD eU x (c.abs σ)).1) ∧
      ((fun _ => false) σ = false → id σ = σ ∧
        (handD c step σ = true →
          (kStep eD eU x (c.abs σ)).1 = c.abs σ)) := by
    intro σ hw _ _
    refine ⟨fun e => by simp at e, fun _ => ⟨rfl, fun hd => ?_⟩⟩
    have := (handD_eq c step σ).1 hd hw
    rw [← hstep]; exact this
  ihave Hcb := (rwD_cb γ c hc g0 γsh okS σ₀ l0 eD eU x hx hval hk γt Φ (fun _ => false)
    (handD c step) (fun _ => True) id h
    (fun σ _ => keysIn_refl _ σ) (fun σ _ => Or.inl rfl)) $$ [Hc]
  · isplitl []
    · iexact Hc
    · iintro !> %_ _
      ipureintro; trivial
  imod Hcb $$ %σ %Hpre Ha HW Htok with ⟨Ha, HW, HQ, Hr, -⟩
  have hd : handD c step σ = true := (handD_eq c step σ).2 Hid
  isimp only [Bool.false_or, hd, ↓reduceIte] at HQ
  isimp only [id_eq] at Ha
  isimp only [id_eq] at HW
  imodintro
  isplitl [Ha]
  · iexact Ha
  isplitl [HW]
  · iexact HW
  iframe HQ Hr

/-- **`rwD_hand`'s step for a pending write** (`pendD_cb` at the identity: the pending write takes effect at the
state read, its token consumed). -/
theorem pendD_handCb (γ : KNames) (c : StoreCfg GF DObj) (hc : CfgD c) (g0 : HSt)
    (γsh : GName) (okS : mvcc.Change → Prop) (σ₀ : KVState) (l0 : List (List mvcc.Change))
    (eD eU : GoInterface) (n : Nat) (x : Input) (step : KSt DObj → KSt DObj)
    (hstep : ∀ ks, step ks = (kStep eD eU x ks).1) :
    ⊢ □ (∀ σ, ⌜l0 <+: σ.changes ∧ etcd_dist.KVExt σ₀ σ ∧ etcd_dist.PfxChOk regP okS σ.changes ∧ kvRoom σ ∧
          σ.rev + 1 ≤ 2 ^ 61⌝ -∗
      monoListAuthOwn γsh 1 σ.changes -∗ kInvDV γ c g0 γsh σ₀ (etcd_dist.pfxVH regP σ) -∗
        pendTok γ n x -∗ ⌜kvWf c σ → step (c.abs σ) = c.abs σ⌝ -∗ |={kvPfxCbRW}=>
          (monoListAuthOwn γsh 1 σ.changes ∗ kInvDV γ c g0 γsh σ₀ (etcd_dist.pfxVH regP σ) ∗ iprop(True) ∗ rdFacts c σ)) := by
  iintro !> %σ %Hpre Ha HW Htok %Hid
  have h : ∀ σ, kvWf c σ → σ.rev + 2 < 2 ^ 63 → (fun _ => True) σ →
      ((fun _ => false) σ = true → kvWf c (id σ) ∧ c.abs (id σ) = (kStep eD eU x (c.abs σ)).1) ∧
      ((fun _ => false) σ = false → id σ = σ ∧
        (handD c step σ = true →
          (kStep eD eU x (c.abs σ)).1 = c.abs σ)) := by
    intro σ hw _ _
    refine ⟨fun e => by simp at e, fun _ => ⟨rfl, fun hd => ?_⟩⟩
    have := (handD_eq c step σ).1 hd hw
    rw [← hstep]; exact this
  ihave Hcb := (pendD_cb γ c hc g0 γsh okS σ₀ l0 eD eU n x (fun _ => false)
    (handD c step) (fun _ => True) id h
    (fun σ _ => keysIn_refl _ σ) (fun σ _ => Or.inl rfl)) $$ []
  · iintro !> %_ _
    ipureintro; trivial
  have Hpre4 := And.intro Hpre.1 (And.intro Hpre.2.1 (And.intro Hpre.2.2.1 Hpre.2.2.2.1))
  imod Hcb $$ %σ %Hpre4 Ha HW Htok with ⟨Ha, HW, -, Hr, -⟩
  isimp only [id_eq] at Ha
  isimp only [id_eq] at HW
  imodintro
  isplitl [Ha]
  · iexact Ha
  isplitl [HW]
  · iexact HW
  isplitl []
  · itrivial
  iexact Hr

/-- **A `Delete`'s or `GuaranteedUpdate`'s firing is the family's** (`rwD_au`). -/
theorem rwD_k8sAuRWD (γ : KNames) (c : StoreCfg GF DObj) (hc : CfgD c) (g0 : HSt) (γk : KVNames)
    (γs γsh : GName) (okS : mvcc.Change → Prop) (σ₀ : KVState) (l0 : List (List mvcc.Change))
    (eD eU : GoInterface) (x : Input) (hx : InOk x) (hval : x.Val'.length ≤ 2 ^ 20)
    (hk : x.Kind' = W64 1 ∨ x.Kind' = W64 2) (step : KSt DObj → KSt DObj)
    (hstep : ∀ ks, step ks = (kStep eD eU x ks).1) (γt : GName) (Φ : val → IProp GF) :
    □ (etcd_dist.kvPfxHP γk regP γs okS γsh σ₀ ∗ kInvD γ c g0 γs γsh σ₀ ∗ monoListLbOwn γsh l0 ∗
      rwCallD γ g0 γt x Φ) ⊢
    k8sAuRWD γk c okS step iprop(dghostVar γt (DFrac.own 1) () ∗ ⧗ 1) (fun σ =>
      iprop(contAt g0 x (kStep eD eU x (c.abs σ)).2 Φ ∗ ansOk c (kStep eD eU x (c.abs σ)).2 ∗
        ⌜OutRevsBelow (2 ^ 61) x (kStep eD eU x (c.abs σ)).2⌝)) := by
  iintro #H
  iunfold k8sAuRWD
  isplit
  · imodintro
    iintro %op %ok %hand %A %hop #HA
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hop
    have h' : ∀ σ, kvWf c σ → σ.rev + 2 < 2 ^ 63 → A σ →
        (ok σ = true → kvWf c (kvOpStep op σ) ∧
          c.abs (kvOpStep op σ) = (kStep eD eU x (c.abs σ)).1) ∧
        (ok σ = false → kvOpStep op σ = σ ∧ (hand σ = true → (kStep eD eU x (c.abs σ)).1 = c.abs σ)) := by
      intro σ a b d
      have := h6 σ a b d
      simp only [hstep] at this
      exact this
    iapply (rwD_au γ c hc g0 γk γs γsh okS σ₀ l0 eD eU x hx hval hk γt Φ op h1 h2 h3 ok hand A h' h4 h5)
    icases H with ⟨H1, H2, H3, H4⟩
    iframe H1 H2 H3 H4 HA
  · icases H with ⟨H1, H2, H3, H4⟩
    iapply (rwD_hand γ c hc g0 γk γs γsh okS σ₀ l0 step)
    isplitl []
    · iexact H1
    isplitl []
    · iexact H2
    isplitl []
    · iexact H3
    ihave #Hcb := (rwD_handCb γ c hc g0 γsh okS σ₀ l0 eD eU x hx hval hk step hstep γt Φ) $$ H4
    iintro !> %σ %Hpre Ha HW ⟨Htok, -⟩ %Hid
    iapply Hcb $$ %σ %Hpre Ha HW Htok %Hid

/-- **A pending write's late firing is the family's** (`pendD_rw`). -/
theorem pendD_k8sAuRWD (γ : KNames) (c : StoreCfg GF DObj) (hc : CfgD c) (g0 : HSt) (γk : KVNames)
    (γs γsh : GName) (okS : mvcc.Change → Prop) (σ₀ : KVState) (l0 : List (List mvcc.Change))
    (eD eU : GoInterface) (n : Nat) (x : Input) (step : KSt DObj → KSt DObj)
    (hstep : ∀ ks, step ks = (kStep eD eU x ks).1) :
    □ (etcd_dist.kvPfxHP γk regP γs okS γsh σ₀ ∗ kInvD γ c g0 γs γsh σ₀ ∗ monoListLbOwn γsh l0) ⊢
    k8sAuRWD γk c okS step iprop(pendTok γ n x ∗ ⧗ 1) (fun _ => iprop(True)) := by
  iintro #H
  iunfold k8sAuRWD
  isplit
  · imodintro
    iintro %op %ok %hand %A %hop #HA
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hop
    have h' : ∀ σ, kvWf c σ → σ.rev + 2 < 2 ^ 63 → A σ →
        (ok σ = true → kvWf c (kvOpStep op σ) ∧
          c.abs (kvOpStep op σ) = (kStep eD eU x (c.abs σ)).1) ∧
        (ok σ = false → kvOpStep op σ = σ ∧ (hand σ = true → (kStep eD eU x (c.abs σ)).1 = c.abs σ)) := by
      intro σ a b d
      have := h6 σ a b d
      simp only [hstep] at this
      exact this
    iapply (pendD_rw γ c hc g0 γk γs γsh okS σ₀ l0 eD eU n x op h1 h2 h3 ok hand A h' h4 h5)
    icases H with ⟨H1, H2, H3⟩
    iframe H1 H2 H3 HA
  · icases H with ⟨H1, H2, H3⟩
    iapply (rwD_hand γ c hc g0 γk γs γsh okS σ₀ l0 step)
    isplitl []
    · iexact H1
    isplitl []
    · iexact H2
    isplitl []
    · iexact H3
    iintro !> %σ %Hpre Ha HW ⟨Htok, -⟩ %Hid
    ihave Hcb := (pendD_handCb γ c hc g0 γsh okS σ₀ l0 eD eU n x step hstep)
    iapply Hcb $$ %σ %Hpre Ha HW Htok %Hid

/-- **`k8sAuRWD` meets the store's laws** (K8-21, `RWLaws`), for a key under `/registry/` and a share admitting
every change (`hokS`, as `k8sAu1D_optPut`): the read law is its second clause; the store's conditional
transactions on the key are local to `/registry/` (`pfxLocal_txnOf`), so its first clause gives the client's
update at `rwMask`, weakened to the client's mask (`rwMask_sub`). -/
theorem k8sAuRWD_laws (c : StoreCfg GF DObj) (okS : mvcc.Change → Prop) (hokS : ∀ ch, okS ch)
    (key : GoString) (hreg : regP <+: key) (step : KSt DObj → KSt DObj) (W : IProp GF)
    (Φ : KVState → IProp GF) :
    RWLaws c key step W Φ (fun γv => k8sAuRWD γv c okS step W Φ) := by
  refine ⟨fun γv _ => ?_, ?_⟩
  · unfold k8sAuRWD
    iintro ⟨-, H⟩
    iexact H
  intro γv _ op ok hand A hop ⟨h, hk, hone⟩
  have hkv : op.isKV := by
    rcases hop with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  have hloc : etcd_dist.PfxLocal regP (kvOpStep op) := by
    rcases hop with ⟨rev, rfl⟩ | ⟨v, rev, rfl⟩ <;>
    · apply etcd_dist.pfxLocal_txnOf
      intro o ho
      simp only [List.mem_append, List.mem_singleton, ↓reduceIte] at ho
      rcases ho with rfl | rfl <;> exact hreg
  have hp : OpOkD c okS op ∧ RWOkD c step op ok hand A :=
    ⟨⟨hkv, hloc, fun _ _ _ _ _ ch _ => hokS ch, hk, hone⟩, h⟩
  unfold kvOpAu1 kvAu1 k8sAuRWD
  iintro ⟨⟨#H1, -⟩, HW, #HA⟩
  ihave H := H1 $$ %op %ok %hand %A %hp HA
  ihave HAU := H $$ HW
  iunfold kvOpAu1RW at HAU
  iapply (atomic_update_mask_weaken rwMask_sub)
  iexact HAU

/-- **The maker of a `Get`'s read updates, on the shared KV** (`get_maker`). -/
theorem getD_maker (γ : KNames) (c : StoreCfg GF DObj) (hc : CfgD c) (g0 : HSt) (ms : List KVNames)
    (γs γsh : GName) (okS : mvcc.Change → Prop) (σ₀ : KVState) (l0 : List (List mvcc.Change))
    (eD eU : GoInterface) (γc γt γp : GName) (x : Input) (hx : InOk x) (hval : x.Val'.length ≤ 2 ^ 20)
    (hk : x.Kind' = W64 3) (Φ : val → IProp GF) :
    □ ([∗list] sv ∈ ms, etcd_dist.kvPfxHP sv regP γs okS γsh σ₀) ∗ kInvD γ c g0 γs γsh σ₀ ∗
      monoListLbOwn γsh l0 ∗ getCallD γ c g0 eD eU γc γt γp x Φ ∗
      dghostVar γp (DFrac.own 1) (none : Option w64) ⊢
      (iprop(∀ (R m : w64), |==> □ [∧list] sv ∈ ms,
        ⌜(fun σ => readQD c γc R σ) = fun _ => iprop(True)⌝ ∨
          kvReadAu sv (fun σ => readQD c γc R σ)) : IProp GF) := by
  iintro ⟨#Hpfx, #Hinv, #Hl0, #Hc, Hp⟩ %R %m
  imod dghostVar_update (some R) γp none $$ Hp with Hp
  imod dghostVar_persist γp 1 _ $$ Hp with #Hp
  imodintro
  imodintro
  refine BigAndL.bigAndL_intro (PROP := IProp GF) fun j sv hj => ?_
  have hsv : sv ∈ ms := List.mem_of_getElem? hj
  iintro ⟨⟨⟨⟨#Hpfx, #Hinv⟩, #Hl0⟩, #Hc⟩, #Hp⟩
  iright
  ihave #Hsv := (BigSepL.bigSepL_mem
    (Φ := fun sv : KVNames => etcd_dist.kvPfxHP (GF := GF) sv regP γs okS γsh σ₀) hsv) $$ Hpfx
  iapply getD_read_au γ c hc g0 sv γs γsh okS σ₀ l0 eD eU γc γt γp x hx hval hk R Φ
  isplitr
  · iexact Hsv
  isplitr
  · iexact Hinv
  isplitr
  · iexact Hl0
  isplitr
  · iexact Hc
  iexact Hp

end defs

end k8s_dist
end EtcdGrove
end Perennial
