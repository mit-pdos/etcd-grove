/-
A client's transactions that change what their caller owns of etcd's current state
(`isEtcdTxnKVU`), for `Spec/go_etcd_io/etcd/client/v3/concurrency/{stm__commit,runSTM,NewSTM,...}.lean`.
Lean-first (no Rocq counterpart). See `decisions.md`, "STM: the commit's update runs when etcd runs it".

`isEtcdTxnKV` says what a committed transaction did only in the result of a `Commit()` that returned
`nil`. A transaction may also commit and its reply be lost: `Commit()` returns an error, and a caller
that keeps an invariant of etcd's current key-values learns nothing, so it cannot keep it. Here the
caller hands `Commit()` an atomic update (`etcdUpdate`), which runs at the instant etcd runs the
transaction, whatever `Commit()` returns later (and, after an error, possibly after it returned):

* the update starts from the caller's `Pre` and ends in `Post`; it runs only if the transaction
  writes, so that a result `nil` gives `Post` (it wrote) or `Pre` back (it did not);
* it sees etcd's current state through the client's view (`EtcdView`), which the client chooses:
  what `own` of the current state its callers can hold. A client whose callers hold nothing
  (`EtcdView.blind`) is any `isEtcdTxnKV` (`isEtcdTxnKVU_of_txnKV`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvMutexLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI go_etcd_io.etcd.client.v3.concurrency go_etcd_io.etcd.api.v3

/-- **What a client lets its callers own of etcd's current key-values** (under the prefix it is used
at): `own x`, a predicate the caller keeps (in an invariant, when it is shared), for the state shown
by `x` (`shows x s`: the key-values are `s`), and the mask at which the client runs its callers'
updates. For a client over a KV whose current key-values under the prefix are owned as
`cur s`: `X := List EtcdKv`, `own := cur`, `shows x s := x = s`. `lease l`: its callers' transactions may attach the lease `l` to a put (by default
only `0`, none: what a KV whose lease mode has no leases answers). -/
structure EtcdView (GF : BundledGFunctors) where
  X : Type
  own : X → IProp GF
  shows : X → List EtcdKv → Prop
  mask : CoPset
  lease : w64 → Prop := fun l => l = W64 0

/-- The view of a client whose callers own nothing of the current state. -/
def EtcdView.blind {GF : BundledGFunctors} : EtcdView GF :=
  { X := Unit, own := fun _ => iprop(True), shows := fun _ _ => True, mask := ⊤, lease := fun _ => True }

/-- **An operation of a builder whose puts attach leases of `P`** (`0`: none), and keep no key's lease. -/
def _root_.Perennial.EtcdGrove.TxnOp.LeaseIn (P : w64 → Prop) : TxnOp → Prop
  | .get _ => True
  | .delete _ => True
  | .put _ _ l => P l
  | .putIgnVal _ l => ∃ l', l = some l' ∧ P l'
  | .putKeep _ _ => False
  | .txn _ _ _ => False

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]

/-- **`s` is a state of etcd's history** (persistent), as far as another state of it can tell: its
key-values have positive mod revisions, and agree with those of any state `etcdState a pfx s0` on a
key and a mod revision (`etcdState_modrev_det`). What the client can say of the state a transaction
is running on, before its reply (`etcdHist_of_state`: true of `etcdState`'s). -/
def etcdHist (pfx : GoString) (s : List EtcdKv) : IProp GF :=
  iprop(⌜∀ v ∈ s, 0 < sint.Z v.modRev⌝ ∗
    □ ∀ (a : w64) (s0 : List EtcdKv), □ etcdState a pfx s0 -∗
      ⌜∀ v ∈ s0, ∀ v' ∈ s, v.key = v'.key → v.modRev = v'.modRev → v = v'⌝)

instance etcdHist_persistent (pfx : GoString) (s : List EtcdKv) :
    Persistent (etcdHist (GF := GF) pfx s) := by
  unfold etcdHist; infer_instance

/-- **The caller's update of etcd's state** through the client's view `V`, an atomic update from
`Pre` to `Post` (persistent: `Pre` is what it consumes). It opens the view (`own x`); then either it
gives `own x` back, unchanged, for `Pre`, or etcd steps, at revision `r`, from the state `s` that `x`
shows to an `s'` with `step r s s'`, and it gives `Post r s s'`. A caller with an atomic update takes
that update as `Pre`. -/
def etcdUpdate (V : EtcdView GF) (Pre : IProp GF)
    (step Post : w64 → List EtcdKv → List EtcdKv → IProp GF) : IProp GF :=
  iprop(□ (Pre ={V.mask, ∅}=∗ ∃ x : V.X, V.own x ∗
    ((V.own x ={∅, V.mask}=∗ Pre) ∧
      ∀ (r : w64) (s s' : List EtcdKv) (x' : V.X), ⌜V.shows x s ∧ V.shows x' s'⌝ -∗ step r s s' -∗
        V.own x' ={∅, V.mask}=∗ Post r s s')))

instance etcdUpdate_persistent (V : EtcdView GF) (Pre : IProp GF)
    (step Post : w64 → List EtcdKv → List EtcdKv → IProp GF) :
    Persistent (etcdUpdate V Pre step Post) := by
  unfold etcdUpdate; infer_instance

/-- What holds of the revision `r` a transaction `t` under `pfx` runs at, and of the state `s` it
runs on, for a caller that knows that etcd has reached `lo` (as in `txnCommitResult`). -/
def TxnRunOk (pfx : GoString) (lo : w64) (t : TxnModel) (r : w64) (s : List EtcdKv) : Prop :=
  (t.linearizable = true → sint.Z lo ≤ sint.Z r) ∧ 0 < sint.Z r ∧ sint.Z r < 2 ^ 63 - 1 ∧
    EtcdStateWf pfx s

/-- **What etcd does running the transaction `t`, when it writes**: from `s` to the state `t` leaves
at `r`. -/
def txnStep (pfx : GoString) (lo : w64) (t : TxnModel) (r : w64) (s s' : List EtcdKv) : IProp GF :=
  iprop(⌜TxnRunOk pfx lo t r s ∧ s' = (runTxn r s t).2.1 ∧ txnWrote (runTxn r s t).2.2 = true⌝ ∗
    etcdHist pfx s)

/-- **What `Commit()` returns** for the transaction `t`, called with the update from `Pre` to `Post`:
an error (the update may have run, or run later); or `txnCommitResult`'s facts and, if the
transaction wrote, `Post` of its revision and states; if not, `Pre` back. -/
def txnCommitResultU (pfx : GoString) (lo : w64) (t : TxnModel) (Pre : IProp GF)
    (Post : w64 → List EtcdKv → List EtcdKv → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil⌝ ∨
    (⌜err = GoInterface.nil⌝ ∗ ∃ (r : w64) (s : List EtcdKv),
      txnRespAt resp r (runTxn r s t).1 (t.branch (runTxn r s t).1) (runTxn r s t).2.2 ∗
      etcdReached r ∗ ⌜TxnRunOk pfx lo t r s⌝ ∗
      txnStates pfx r s (runTxn r s t).2.1 (txnWrote (runTxn r s t).2.2) ∗
      (if txnWrote (runTxn r s t).2.2 then Post r s (runTxn r s t).2.1 else Pre)))

/-- **The builder** `t`, whose `Commit()` takes the caller's update: `If`, `Then` and `Else` as
`txnBuilderSpec`'s; `Commit()`, for a transaction under `pfx` whose gets read the transaction's
revision and are `getExact`, and whose puts attach leases the client's view admits, takes `Pre` and the update of the state the transaction makes
(`txnStep`), and returns `txnCommitResultU`. -/
def txnBuilderSpecU (V : EtcdView GF) (t : GoInterfaceOk) (pfx : GoString)
    (B : TxnBuild → IProp GF) : IProp GF :=
  iprop(
    (□ ∀ (b : TxnBuild) (sl : GoSlice) (ms : List CmpModel),
      {{ B b ∗ cmpsAt sl ms ∗ ⌜b.cif = false ∧ b.cthen = false ∧ b.celse = false⌝ }}
        (App (Val #(methods t.ty go!"If" t.v)) (Val #sl))
      {{ RET #(GoInterface.ok t);
          B { b with model := { b.model with cmps := b.model.cmps ++ ms }, cif := true } }}) ∗
    (□ ∀ (b : TxnBuild) (sl : GoSlice) (os : List OpFull) (ops : List TxnOp),
      {{ B b ∗ opsAt sl os ∗ ⌜os.map txnOpOf = ops.map some ∧ b.cthen = false ∧
          b.celse = false⌝ }}
        (App (Val #(methods t.ty go!"Then" t.v)) (Val #sl))
      {{ RET #(GoInterface.ok t);
          B { b with model := { b.model with thenOps := b.model.thenOps ++ ops },
                     cthen := true } }}) ∗
    (□ ∀ (b : TxnBuild) (sl : GoSlice) (os : List OpFull) (ops : List TxnOp),
      {{ B b ∗ opsAt sl os ∗ ⌜os.map txnOpOf = ops.map some ∧ b.celse = false⌝ }}
        (App (Val #(methods t.ty go!"Else" t.v)) (Val #sl))
      {{ RET #(GoInterface.ok t);
          B { b with model := { b.model with elseOps := b.model.elseOps ++ ops },
                     celse := true } }}) ∗
    (□ ∀ (b : TxnBuild) (lo : w64) (Pre : IProp GF)
        (Post : w64 → List EtcdKv → List EtcdKv → IProp GF),
      {{ levelTok 0 ∗ B b ∗ etcdReached lo ∗
          ⌜b.model.Under pfx ∧ txnSizeOk b.model ∧
            ∀ o : OpFull, TxnOp.get o ∈ b.model.thenOps ++ b.model.elseOps →
              o.base.rev = W64 0 ∧ o.getExact⌝ ∗
          ⌜∀ op ∈ b.model.thenOps ++ b.model.elseOps, op.LeaseIn V.lease⌝ ∗
          Pre ∗ etcdUpdate V Pre (txnStep pfx lo b.model) Post }}
        (App (Val #(methods t.ty go!"Commit" t.v)) (Val #()))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          levelTok 0 ∗ txnCommitResultU pfx lo b.model Pre Post resp err }}))

instance txnBuilderSpecU_persistent (V : EtcdView GF) (t : GoInterfaceOk) (pfx : GoString)
    (B : TxnBuild → IProp GF) : Persistent (txnBuilderSpecU V t pfx B) := by
  unfold txnBuilderSpecU; infer_instance

/-- **The client's transactions, with their callers' updates** (`clientv3.KV`'s `Txn`; a
definition, the assumption a caller makes of `client.KV`, as `isEtcdTxnKV`): `kv.Txn(ctx)` returns a
builder in its empty state. -/
def isEtcdTxnKVU (V : EtcdView GF) (kv : GoInterfaceOk) (pfx : GoString) : IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)),
    {{ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
      (App (Val #(methods kv.ty go!"Txn" kv.v)) (Val #(GoInterface.ok ctx)))
    {{ (t : GoInterfaceOk), RET #(GoInterface.ok t);
        ∃ B : TxnBuild → IProp GF, B TxnBuild.empty ∗ txnBuilderSpecU V t pfx B }})

instance isEtcdTxnKVU_persistent (V : EtcdView GF) (kv : GoInterfaceOk) (pfx : GoString) :
    Persistent (isEtcdTxnKVU (GF := GF) V kv pfx) := by
  unfold isEtcdTxnKVU; infer_instance

end defs

section lemmas
open Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]

/-- etcd's state at a revision is one of its history. -/
theorem etcdHist_of_state (a : w64) (pfx : GoString) (s : List EtcdKv) :
    □ etcdState (GF := GF) a pfx s ⊢ etcdHist pfx s := by
  iintro #Hs
  ihave %Hrevs := etcdState_revs _ _ _ $$ Hs
  unfold etcdHist
  isplitr
  · ipureintro
    intro v hv
    obtain ⟨h1, h2, -, -⟩ := Hrevs v hv
    omega
  imodintro
  iintro %a0 %s0 #Hs0
  iapply etcdState_modrev_det a0 a pfx s0 s
  isplitr
  · iexact Hs0
  · iexact Hs

/-- The state a transaction ran on is one of etcd's history. -/
theorem etcdHist_of_txnStates (pfx : GoString) (r : w64) (s s' : List EtcdKv) (w : Bool) :
    txnStates (GF := GF) pfx r s s' w ⊢ etcdHist pfx s := by
  unfold txnStates
  split
  · iintro ⟨#H1, -⟩
    iapply etcdHist_of_state _ pfx s $$ H1
  · iintro #H1
    iapply etcdHist_of_state _ pfx s $$ H1

/-- An update of nothing, for a client whose callers own nothing. -/
theorem etcdUpdate_blind (step : w64 → List EtcdKv → List EtcdKv → IProp GF) :
    ⊢ etcdUpdate (GF := GF) EtcdView.blind iprop(True) step (fun _ _ _ => iprop(True)) := by
  unfold etcdUpdate EtcdView.blind
  imodintro
  iintro -
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hclose
  iexists ()
  isplitr
  · itrivial
  isplit
  · iintro -
    imod Hclose with -
    imodintro; itrivial
  · iintro %r %s %s' %x' - - -
    imod Hclose with -
    imodintro; itrivial

/-- **Any client's transactions** (`isEtcdTxnKV`) take the updates of callers that own nothing of
the current state: the update runs when `Commit()` returns `nil`. -/
theorem isEtcdTxnKVU_of_txnKV (kv : GoInterfaceOk) (pfx : GoString) :
    isEtcdTxnKV (GF := GF) kv pfx ⊢ isEtcdTxnKVU EtcdView.blind kv pfx := by
  unfold isEtcdTxnKV isEtcdTxnKVU
  iintro #H !> %ctx %cs %Φ !> Hpre HΦ
  ihave #HT := H $$ %ctx %cs
  iapply HT $$ Hpre [HΦ]
  inext
  iintro %t ⟨%B, HB, #HBs⟩
  iapply HΦ
  iexists B
  iframe HB
  iunfold txnBuilderSpec at HBs
  icases HBs with ⟨#HIf, #HThen, #HElse, #HCommit, -⟩
  unfold txnBuilderSpecU
  iframe HIf HThen HElse
  iclear HIf HThen HElse
  iintro !> %b %lo %Pre %Post %Ψ !> ⟨Hlt, HB, #Hlo, %Hb, -, HPre, #Hupd⟩ HΨ
  iapply wp_fupd
  ihave #Hc := HCommit $$ %b %lo
  iapply Hc $$ [Hlt HB] [HPre HΨ]
  · iframe Hlt HB Hlo
    ipureintro; exact ⟨Hb.1, Hb.2.1⟩
  inext
  iintro %resp %err ⟨Hlt, Hres⟩
  ihave #Hres' := txnCommitResultTok_result _ _ _ _ _ $$ Hres
  iunfold txnCommitResult at Hres'
  unfold txnCommitResultU
  icases Hres' with (%Hne | ⟨%Heq, %r, %s, #Hresp, #Hr, %Hrr, #Hts⟩)
  · imodintro
    iapply HΨ
    iframe Hlt
    ileft; ipureintro; exact Hne
  cases hw : txnWrote (runTxn r s b.model).2.2
  · imodintro
    iapply HΨ
    iframe Hlt
    iright
    isplitr
    · ipureintro; exact Heq
    iexists r, s
    rw [hw]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hresp Hr Hts HPre
    ipureintro; exact Hrr
  · ihave #Hh := etcdHist_of_txnStates pfx r s _ _ $$ Hts
    iunfold etcdUpdate at Hupd
    simp only [EtcdView.blind]
    imod Hupd $$ HPre with ⟨%x, Hx, Hc⟩
    icases Hc with ⟨-, Hc⟩
    imod Hc $$ %r %s %((runTxn r s b.model).2.1) %() [] [] Hx with HPost
    · ipureintro; exact ⟨trivial, trivial⟩
    · unfold txnStep
      iframe Hh
      ipureintro; exact ⟨Hrr, rfl, hw⟩
    imodintro
    iapply HΨ
    iframe Hlt
    iright
    isplitr
    · ipureintro; exact Heq
    iexists r, s
    rw [hw]
    simp only [↓reduceIte]
    iframe Hresp Hr Hts HPost
    ipureintro; exact Hrr

end lemmas

end concurrency
end EtcdGrove
end Perennial
