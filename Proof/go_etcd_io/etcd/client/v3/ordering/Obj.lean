/-
Lean-first (no Rocq counterpart).

# The ordering KV's objects (#101 item 8, 2026-12-21)

The predicates the proofs of `client/v3/ordering` (`kv.go`) share, over the view's vocabulary (`Defs.lean`):

* `ordRevLk kv R`: the `*kvOrdering` `kv`'s `revMu`, a guarded `RWMutex` over `prevRev` with `□ R (sint.Z prevRev)`
  (`ordRevP`), with a level-`0` thread pool of its reader tokens (`notes/bounds-plan.md`, B2): `getPrevRev` borrows
  one with the `levelTok 0` its caller holds and gives it back before returning (so `Get` and `Commit` hold the
  token again for the inner `Do`); `setPrevRev` write-locks through the guard.
* `ordObj kv v pfx γ wl dup R V`: the `*kvOrdering` `kv` (persistent): its `KV` field the inner view `v` at `pfx`
  (`kvViewAt`), its `orderViolationFunc` one of contract `V` (`ordVfOk`), its lock `ordRevLk`.
* `txnOrdB tp kv t v pfx γ wl dup R V B' b`: the `*txnOrdering` `tp` (`kvOrdering.Txn`'s) at the build `b`: its `Txn`
  the inner view's builder `t` at `b` (`txnViewSpec`, `B' b`: the wrapper does not prefix, so both builds are `b`),
  its recorded `cmps`/`thenOps`/`elseOps` those of `b.model` (`If`, `Then`, `Else` *replace* them: a part not yet
  set is empty, `b.cif = false → b.model.cmps = []`), its `mu` a `Mutex` over nothing, its `ctx` the caller's.
* `ordSeen hp R V prev`: what `Get` and `Commit` read of an answer: its header `hp`'s revision `rv` (fits in
  `int64`), the floor `R rv`, and `prev ≤ rv` or `V` (`ordQ`'s extras); `getOutV_ordQ`, `txnOutV_ordQ` take
  them off the inner view's answer at the checked update (`ordQ`), leaving the answer at the caller's `Q`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.ordering.Defs
public import Perennial.Proof.sync.RWMutexThreads
public import Perennial.Proof.sync.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace ordering

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

/-- The namespace of the pool of `revMu`'s reader tokens. -/
def ordRevPoolN : Namespace := (nroot .@ "ordering") .@ "revPool"

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.ordering.Assumptions]

/-- **What `revMu` guards** at the fraction `q`: `prevRev`, at a revision of the floor `R`. -/
def ordRevP (kv : Loc) (R : Int → IProp GF) (q : Qp) : IProp GF :=
  iprop(∃ r : w64, typedPointsto (structFieldRef go_etcd_io.etcd.client.v3.ordering.kvOrdering go!"prevRev" kv) r
    (DFrac.own q) ∗ □ R (sint.Z r))

instance ordRevP_fractional (kv : Loc) (R : Int → IProp GF) : Fractional (ordRevP (GF := GF) kv R) where
  fractional q1 q2 := by
    unfold ordRevP
    constructor
    · iintro ⟨%r, Hr, #HR⟩
      icases (typedPointsto_frac_add _ _ q1 q2).1 $$ Hr with ⟨H1, H2⟩
      isplitl [H1]
      · iexists r; iframe; iframe #
      · iexists r; iframe; iframe #
    · iintro ⟨⟨%r1, H1, #HR1⟩, ⟨%r2, H2, -⟩⟩
      icombine H1 H2 gives %Hr
      subst Hr
      iexists r1
      iframe #
      iapply (typedPointsto_frac_add _ _ q1 q2).2; iframe

/-- **The lock of `prevRev`** (persistent): `revMu` a guarded `RWMutex` over `ordRevP`, its reader tokens in a
level-`0` thread pool. -/
def ordRevLk (kv : Loc) (R : Int → IProp GF) : IProp GF :=
  iprop(sync.isRWMutexGuard (structFieldRef go_etcd_io.etcd.client.v3.ordering.kvOrdering go!"revMu" kv) (ordRevP kv R) ∗
    ∃ γp : GName, threadPool.isThreadPoolL ordRevPoolN 0 γp (sync.ownRWMutex (structFieldRef go_etcd_io.etcd.client.v3.ordering.kvOrdering go!"revMu" kv) (ordRevP kv R)))

instance ordRevLk_persistent (kv : Loc) (R : Int → IProp GF) : Persistent (ordRevLk (GF := GF) kv R) := by
  unfold ordRevLk
  haveI := sync.isRWMutexGuard_persistent (GF := GF) (hG := hG)
    (structFieldRef go_etcd_io.etcd.client.v3.ordering.kvOrdering go!"revMu" kv) (ordRevP kv R)
  infer_instance

/-- **The `*kvOrdering` `kv`** (persistent): over the view `v` at `pfx`, with the violation function of contract
`V` and the lock of the floor `R`. -/
def ordObj (kv : Loc) (v : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool)
    (R : Int → IProp GF) (V : IProp GF) : IProp GF :=
  iprop(typedPointsto (structFieldRef go_etcd_io.etcd.client.v3.ordering.kvOrdering go!"KV" kv)
      (GoInterface.ok v) DFrac.discard ∗ kvViewAt v pfx γ wl dup ∗
    (∃ vf : GoFunc, typedPointsto (structFieldRef go_etcd_io.etcd.client.v3.ordering.kvOrdering
      go!"orderViolationFunc" kv) vf DFrac.discard ∗ ordVfOk vf V) ∗
    ordRevLk kv R)

instance ordObj_persistent (kv : Loc) (v : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl)
    (dup : Bool) (R : Int → IProp GF) (V : IProp GF) : Persistent (ordObj (GF := GF) kv v pfx γ wl dup R V) := by
  unfold ordObj; infer_instance

/-- **The `*txnOrdering` `tp` at the build `b`** (see the file header). -/
def txnOrdB (tp kv : Loc) (t v : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool)
    (R : Int → IProp GF) (V : IProp GF) (B' : TxnBuild → IProp GF) (b : TxnBuild) : IProp GF :=
  iprop(typedPointsto (structFieldRef go_etcd_io.etcd.client.v3.ordering.txnOrdering go!"Txn" tp)
      (GoInterface.ok t) DFrac.discard ∗
    typedPointsto (structFieldRef go_etcd_io.etcd.client.v3.ordering.txnOrdering go!"kvOrdering" tp) kv
      DFrac.discard ∗
    (∃ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
      typedPointsto (structFieldRef go_etcd_io.etcd.client.v3.ordering.txnOrdering go!"ctx" tp)
        (GoInterface.ok ctx) DFrac.discard ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd) ∗
    (∃ γm, sync.isMutex γm (structFieldRef go_etcd_io.etcd.client.v3.ordering.txnOrdering go!"mu" tp)
      iprop(True)) ∗
    ordObj kv v pfx γ wl dup R V ∗ txnViewSpec t pfx γ wl dup B' ∗ B' b ∗
    ∃ (csl tsl esl : GoSlice) (ts es : List OpT),
      typedPointsto (structFieldRef go_etcd_io.etcd.client.v3.ordering.txnOrdering go!"cmps" tp) csl
        (DFrac.own 1) ∗ cmpsAt csl b.model.cmps ∗
      typedPointsto (structFieldRef go_etcd_io.etcd.client.v3.ordering.txnOrdering go!"thenOps" tp) tsl
        (DFrac.own 1) ∗ opsTAt tsl ts ∗
      typedPointsto (structFieldRef go_etcd_io.etcd.client.v3.ordering.txnOrdering go!"elseOps" tp) esl
        (DFrac.own 1) ∗ opsTAt esl es ∗
      ⌜OpT.txnOps ts = some b.model.thenOps ∧ OpT.txnOps es = some b.model.elseOps ∧
        (b.cif = false → b.model.cmps = []) ∧ (b.cthen = false → b.model.thenOps = []) ∧
        (b.celse = false → b.model.elseOps = []) ∧
        (∀ c ∈ b.model.cmps, cmpSizeOk (c.pfx pfx)) ∧ OpT.pfxSizeOkL pfx ts ∧ OpT.pfxSizeOkL pfx es⌝)

/-- **What `Get` and `Commit` read of an answer** (persistent; see the file header): the header `hp` points to,
its revision `rv`, the floor at `rv`, and `prev ≤ rv` or `V`. -/
def ordSeen (hp : Loc) (R : Int → IProp GF) (V : IProp GF) (prev : Int) : IProp GF :=
  iprop(∃ (h : Loc) (rv : Nat), typedPointsto hp h DFrac.discard ∗ ⌜h ≠ null⌝ ∗
    typedPointsto (structFieldRef etcdserverpb.ResponseHeader go!"Revision" h) (W64 (rv : Int)) DFrac.discard ∗
    ⌜rv < 2 ^ 63⌝ ∗ □ R rv ∗ (⌜prev ≤ (rv : Int)⌝ ∨ □ V))

instance ordSeen_persistent (hp : Loc) (R : Int → IProp GF) (V : IProp GF) (prev : Int) :
    Persistent (ordSeen (GF := GF) hp R V prev) := by
  unfold ordSeen; infer_instance

/-- **A get's answer at the checked update** (`ordQ` at the answer's revision, a linearizable read): the answer
at the caller's `Q`, and on success what `Get` reads of it (`ordSeen`). -/
theorem getOutV_ordQ (γ : KVNames) (pfx : GoString) (o : OpFull) (R : Int → IProp GF) (V : IProp GF) (prev : Int)
    (Q : KVState → IProp GF) (resp : Loc) (err : GoInterface)
    (hser : (rangeWireOf (o.pfx pfx)).base.serializable = false) :
    getOutV γ pfx o (ordQ R V prev (fun σ => (σ.rev : Int)) Q) resp err ⊢
      getOutV γ pfx o Q resp err ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ordSeen (structFieldRef etcdserverpb.RangeResponse go!"Header" resp) R V prev) := by
  unfold getOutV rangeStOk
  simp only [hser, Bool.false_eq_true, ↓reduceIte]
  iintro (⟨%Herr, %m, Hm, %σ, #HQ, %Hpure⟩ | ⟨%Herr, #Hke⟩)
  · have Hpure' := Hpure
    obtain ⟨-, -, -, Hrev, Hfit, -⟩ := Hpure'
    unfold ordQ
    icases HQ with ⟨#HQ, #HR, #Hor⟩
    iunfold rangeRespMsgK at Hm
    icases Hm with ⟨#Hrecv, Hkvs⟩
    isplitl [Hkvs]
    · ileft
      isplitr
      · ipureintro; exact Herr
      iexists m
      isplitl [Hkvs]
      · iunfold rangeRespMsgK
        isplitr
        · iexact Hrecv
        iexact Hkvs
      iexists σ
      isplitr
      · iexact HQ
      ipureintro; exact Hpure
    iright
    iunfold rangeRespRecv at Hrecv
    icases Hrecv with ⟨-, %h, #Hh, #Hhf, -, -⟩
    iunfold hdrFull at Hhf
    icases Hhf with ⟨%Hhn, -, -, #Hr, -, -⟩
    iunfold ordSeen
    iexists h, σ.rev
    simp only [RangeRespM.unpfx] at *
    rw [Hrev]
    isplitr
    · iexact Hh
    isplitr
    · ipureintro; exact Hhn
    isplitr
    · iexact Hr
    isplitr
    · ipureintro; have := Hfit.lt; omega
    isplitr
    · iexact HR
    iexact Hor
  · isplitl
    · iright
      isplitr
      · ipureintro; exact Herr
      iexact Hke
    ileft
    ipureintro; exact Herr.1

/-- At an answered transaction (not refused at `σ`, its taken path's leases live), `txnRevOf` is the committed
state's revision (`txnOutV`'s header), within one revision of the state's, which fits. -/
theorem txnRevOf_fits (W : TxnModel) (σ : KVState) (h : kvRevFits σ.rev) (href : ¬ txnRefusedAt W σ)
    (hl : txn.txnReadonly W = false → txn.PathsLeaseOk σ.kvs σ.leases.ids
      (W.branch (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs W).1)) :
    ∃ rv : Nat, txnRevOf W σ = (rv : Int) ∧ rv < 2 ^ 63 ∧
      ((if txn.txnReadonly W then σ.rev else
        (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs W).2.1).rev : Nat) = rv) := by
  have hlt := h.lt
  refine ⟨_, ?_, ?_, rfl⟩
  · unfold txnRevOf
    by_cases hro : txn.txnReadonly W = true
    · simp only [hro, ↓reduceIte]
    · have hw : txn.txnReadonly W = false := by simpa using hro
      simp only [hw, Bool.false_eq_true, ↓reduceIte]
      have hign : txn.PathsIgnOk σ.kvs (W.branch (txn.txnOk σ.kvs W)) := by
        unfold txnRefusedAt at href
        exact Classical.byContradiction fun hc => href ⟨hw, hc⟩
      have hlease : txn.PathsLeaseOk σ.kvs σ.leases.ids (W.branch (txn.txnOk σ.kvs W)) := hl hw
      have hst : kvOpStep (.txn W) σ =
          σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs W).2.1 := by
        simp only [kvOpStep]
        simp only [hign, hlease, and_self, ↓reduceIte]
      rw [hst]
  · split
    · omega
    · by_cases hc : (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs W).2.1 = []
      · rw [hc, KVState.commit_nil]; omega
      · rw [KVState.commit_rev _ _ hc]; omega

/-- **The pure part of `Commit`'s precondition** the checked answer needs: a transaction not refused is either
read-only with the trivial update, read-only and linearizable, or writing. -/
def commitArm (W : TxnModel) (Q : KVState → IProp GF) : Prop :=
  txnRefusal W ≠ none ∨ (txn.txnReadonly W = true ∧ Q = fun _ => iprop(True)) ∨
    (txn.txnReadonly W = true ∧ txn.txnServedLocally W = false) ∨ txn.txnReadonly W = false

theorem commitPreV_arm (γ : KVNames) (wl : Option KVWl) (dup : Bool) (W : TxnModel) (Q : KVState → IProp GF) :
    commitPreV γ wl dup W Q ⊢ ⌜commitArm W Q⌝ ∗ commitPreV γ wl dup W Q := by
  unfold commitPreV commitArm
  iintro ⟨%H1, %H2, H3, %H4⟩
  icases H3 with (%Hr | H3)
  · isplitr
    · ipureintro; left; exact Hr
    isplitr
    · ipureintro; exact H1
    isplitr
    · ipureintro; exact H2
    isplitr
    · ileft; ipureintro; exact Hr
    ipureintro; exact H4
  cases dup
  · simp only [BI.intuitionisticallyIf]
    icases H3 with (%Ht | ⟨%Ht, #HAU⟩ | ⟨%Ht, HAU⟩)
    · isplitr
      · ipureintro; right; left; exact Ht
      isplitr; · ipureintro; exact H1
      isplitr; · ipureintro; exact H2
      isplitr
      · iright; ileft; ipureintro; exact Ht
      ipureintro; exact H4
    · isplitr
      · ipureintro; right; right; left; exact Ht
      isplitr; · ipureintro; exact H1
      isplitr; · ipureintro; exact H2
      isplitr
      · iright; iright; ileft
        isplitr
        · ipureintro; exact Ht
        iexact HAU
      ipureintro; exact H4
    · isplitr
      · ipureintro; right; right; right; exact Ht.1
      isplitr; · ipureintro; exact H1
      isplitr; · ipureintro; exact H2
      isplitl [HAU]
      · iright; iright; iright
        isplitr
        · ipureintro; exact Ht
        iexact HAU
      ipureintro; exact H4
  · simp only [BI.intuitionisticallyIf]
    icases H3 with #H3
    ihave #H3' := H3
    icases H3' with (%Ht | ⟨%Ht, -⟩ | ⟨%Ht, -⟩)
    · isplitr
      · ipureintro; right; left; exact Ht
      isplitr; · ipureintro; exact H1
      isplitr; · ipureintro; exact H2
      isplitr
      · iright; iexact H3
      ipureintro; exact H4
    · isplitr
      · ipureintro; right; right; left; exact Ht
      isplitr; · ipureintro; exact H1
      isplitr; · ipureintro; exact H2
      isplitr
      · iright; iexact H3
      ipureintro; exact H4
    · isplitr
      · ipureintro; right; right; right; exact Ht.1
      isplitr; · ipureintro; exact H1
      isplitr; · ipureintro; exact H2
      isplitr
      · iright; iexact H3
      ipureintro; exact H4

/-- **A transaction's answer at the checked update** (`ordQ` at `txnRevOf`): the answer at the caller's `Q`, and
on success what `Commit` reads of it (`ordSeen`), for a transaction of `Commit`'s precondition (`commitArm`). -/
theorem txnOutV_ordQ (γ : KVNames) (dup : Bool) (pfx : GoString) (t : TxnModel) (R : Int → IProp GF)
    (V : IProp GF) (prev : Int) (Q : KVState → IProp GF) (resp : Loc) (err : GoInterface)
    (harm : commitArm (txnWireOf (t.pfx pfx)) (ordQ R V prev (txnRevOf (txnWireOf (t.pfx pfx))) Q)) :
    txnOutV γ dup pfx t (ordQ R V prev (txnRevOf (txnWireOf (t.pfx pfx))) Q) resp err ⊢
      txnOutV γ dup pfx t Q resp err ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ordSeen (structFieldRef etcdserverpb.TxnResponse go!"Header" resp) R V prev) := by
  unfold txnOutV
  iintro (⟨%Herr, %m, %σ, Hm, HQ, %Hpure, #Hlb⟩ | ⟨%Herr, #Hke, Hd⟩)
  · obtain ⟨Hsucc, Hresps, Hrev, Hfit, Hlog, Hlog2, Href, Hlease, Hrefusal⟩ := Hpure
    obtain ⟨rv, Hrv, Hrvlt, Hrveq⟩ := txnRevOf_fits (txnWireOf (t.pfx pfx)) σ Hfit Href
      (fun hw => by rw [← Hsucc]; exact Hlease hw)
    -- the update at `σ`: the caller's `Q σ` and `ordQ`'s extras
    ihave HQ' : iprop((if txn.txnReadonly (txnWireOf (t.pfx pfx)) then
          (if txn.txnServedLocally (txnWireOf (t.pfx pfx)) then iprop(client.kvPast γ σ) else iprop(□ Q σ))
         else Q σ) ∗ □ R (txnRevOf (txnWireOf (t.pfx pfx)) σ) ∗
        (⌜prev ≤ txnRevOf (txnWireOf (t.pfx pfx)) σ⌝ ∨ □ V)) $$ [HQ]
    · unfold commitArm at harm
      rcases harm with hr | ⟨hro, hQ⟩ | ⟨hro, hser⟩ | hw
      · exact absurd Hrefusal hr
      · -- read-only, the trivial update: `ordQ … σ` is `True`
        have hσ : ordQ R V prev (txnRevOf (txnWireOf (t.pfx pfx))) Q σ = iprop(True) := congrFun hQ σ
        ihave HO : iprop(□ ordQ R V prev (txnRevOf (txnWireOf (t.pfx pfx))) Q σ) $$ []
        · rw [hσ]; imodintro; itrivial
        unfold ordQ at *
        icases HO with ⟨#HQσ, #HRσ, #Horσ⟩
        simp only [hro, ↓reduceIte]
        by_cases hs : txn.txnServedLocally (txnWireOf (t.pfx pfx)) = true
        · simp only [hs, ↓reduceIte]
          iframe HQ
          iframe #
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          iframe #
      · simp only [hro, hser, Bool.false_eq_true, ↓reduceIte]
        unfold ordQ
        icases HQ with ⟨#HQσ, #HRσ, #Horσ⟩
        iframe #
      · simp only [hw, Bool.false_eq_true, ↓reduceIte]
        unfold ordQ
        icases HQ with ⟨HQσ, #HRσ, #Horσ⟩
        iframe HQσ
        iframe #
    icases HQ' with ⟨HQ, #HR, #Hor⟩
    iunfold txnRespMsgK at Hm
    icases Hm with ⟨%Hnn, %h, %sl, %ps, #Hh, #Hhf, Hsuc, #Hrs, #Hsl, Hops⟩
    isplitl [Hops HQ Hsuc]
    · ileft
      isplitr
      · ipureintro; exact Herr
      iexists m, σ
      iframe HQ
      iframe #
      isplitl [Hops Hsuc]
      · iunfold txnRespMsgK
        isplitr
        · ipureintro; exact Hnn
        iexists h, sl, ps
        iframe Hsuc
        iframe #
        iexact Hops
      ipureintro; exact ⟨Hsucc, Hresps, Hrev, Hfit, Hlog, Hlog2, Href, Hlease, Hrefusal⟩
    iright
    iunfold hdrFull at Hhf
    icases Hhf with ⟨%Hhn, -, -, #Hr, -, -⟩
    iunfold ordSeen
    iexists h, rv
    simp only [TxnRespM.unpfx] at *
    rw [Hrev, Hrveq, Hrv]
    isplitr
    · iexact Hh
    isplitr
    · ipureintro; exact Hhn
    isplitr
    · iexact Hr
    isplitr
    · ipureintro; exact Hrvlt
    isplitr
    · iexact HR
    iexact Hor
  · isplitl
    · iright
      isplitr
      · ipureintro; exact Herr
      isplitr
      · iexact Hke
      iintro %Hd0
      icases Hd $$ %Hd0 with ⟨%d, #Hdesc, Hd⟩
      iexists d
      isplitr
      · iexact Hdesc
      isplit
      · icases Hd with ⟨Hd, -⟩
        iintro %Hk
        icases Hd $$ %Hk with ⟨%σ, HQ, %Href⟩
        iexists σ
        unfold ordQ
        icases HQ with ⟨HQ, -, -⟩
        isplitl
        · iexact HQ
        ipureintro; exact Href
      · icases Hd with ⟨-, %Hd⟩
        ipureintro; exact Hd
    ileft
    ipureintro; exact Herr.1

end defs

end ordering
end EtcdGrove
end Perennial
