/-
Lean-first (no Rocq counterpart).

# The ordering KV as a view of etcd's store (#101 item 8, 2026-12-21)

`client/v3/ordering`'s `NewKV(kv, vf)` wraps a `clientv3.KV` `kv` in a `*kvOrdering` that keeps `prevRev`, the
highest revision of a `Get` or `Commit` answer it has seen (`setPrevRev` only raises it, under an `RWMutex`):

- **`Get`** reads `prevRev` once (`getPrevRev`), sends `OpGet(key, opts...)` through the inner `Do`, and accepts an
  answer whose header revision is at least `prevRev`, recording a higher one; below it, it calls the violation
  function `vf(op, r, prevRev)`: an error is returned, `nil` retries (`kv.go:56-79`).
- **`Txn`** returns a `*txnOrdering` over the inner `Txn(ctx)` builder; `If`, `Then`, `Else` record their arguments
  and forward them to the inner builder; **`Commit`** does not commit the inner builder: it sends
  `OpTxn(cmps, thenOps, elseOps)` through the inner `Do`, with `Get`'s check (`kv.go:136-157`).
- **`Put`, `Delete`, `Do`, `Compact`** are the inner `KV`'s, promoted: unchecked (`Do` too:
  `nonissues/etcd-ordering-do-unchecked.md`). `GetStream` returns `Unimplemented`.

**The view** (`kvOrdAt w pfx γ wl dup R V`): `w`'s `Put`, `Delete`, `Do` are the inner view's (`kvViewAt`, #100);
its `Get` and `Commit` are the inner view's at the prefixed request, with the check:

- **The revision floor `R`** (persistent, chosen by the caller: in etcd_safe's kv workload a revision the store has
  reached). The wrapper keeps `R prevRev` (`NewKV` takes `R 0`). For each `Get` and `Commit`, the caller's update is
  given `R prev` of the `prevRev` the call read, and its commit returns, with the caller's `Q σ`, `R` of the answer's
  revision and either `prev ≤` that revision or the violation function's precondition `V` (`ordQ`). So a caller
  that can bound every answer by its floor never reaches the violation function.
- **The violation function** (`ordVfOk vf V`): called with `V`, it returns an error (`err ≠ nil`) or does not return
  (a panic: `V` false). One that returns `nil` (asks for a retry: the stock `NewOrderViolationSwitchEndpointClosure`)
  is not covered: the retry would send the request again, a write transaction included (etcd issue 22086).
- A `Get` needs a linearizable read with an update (the floor comes from its commit): not a serializable one.
- `Get` and `Commit` return the inner view's result (`getOutV`, `txnOutV`), or `vf`'s error with `V`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.namespace.KVView
public import Proof.go_etcd_io.etcd.client.v3.ordering.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace client

/-- **The revision of a transaction's answer** at the state `σ` its update fired at (`txnOutV`'s `m.hdr.revision`):
the state's for a read-only one, the stepped state's for a writing one (`kvOpStep`: the committed state's when the
apply runs it; the state's own when the apply refuses it, whose answer is an error and carries no revision). (Until
2026-12-21 the committed state's whether or not the apply refused it: then the floor `R` at it could not be given at
a refused transaction, whose state stays below that revision; #101 item 8, ord-pf.) -/
def txnRevOf (W : TxnModel) (σ : KVState) : Int :=
  ((if txn.txnReadonly W then σ.rev else (kvOpStep (.txn W) σ).rev : Nat) : Int)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The violation function's contract** (`OrderViolationFunc`): called with `V`, on any arguments, it returns an
error (a `nil` would make the wrapper retry; not covered), or does not return. -/
def ordVfOk (vf : GoFunc) (V : IProp GF) : IProp GF :=
  iprop(□ ∀ (op : go_etcd_io.etcd.client.v3.Op) (r : go_etcd_io.etcd.client.v3.OpResponse) (prev : w64),
    {{ □ V }} (App (App (App (Val #vf) (Val #op)) (Val #r)) (Val #prev))
    {{ (err : GoInterface), RET #err; ⌜err ≠ GoInterface.nil⌝ }})

instance ordVfOk_persistent (vf : GoFunc) (V : IProp GF) : Persistent (ordVfOk (GF := GF) vf V) := by
  unfold ordVfOk; infer_instance

/-- **The caller's update's commit, checked** (see the file header): the caller's `Q σ`, the floor `R` at the
answer's revision `rev σ`, and the answer at the floor `prev` the call read, or `V`. -/
def ordQ (R : Int → IProp GF) (V : IProp GF) (prev : Int) (rev : KVState → Int) (Q : KVState → IProp GF) :
    KVState → IProp GF :=
  fun σ => iprop(Q σ ∗ □ R (rev σ) ∗ (⌜prev ≤ rev σ⌝ ∨ □ V))

/-- **The ordering view's `Get`** (a part of `kvOrdAt`): `kvViewGet`'s at the prefixed range, a linearizable one, its
update given the floor `prev` the call read (`□ R prev`) and checked (`ordQ`); the inner view's answer
(`getOutV`), or the violation function's error with `V`. The key of the `Op` the options make is not empty
(`(opGetModel key opts).key ≠ []`, not only `key`: the wrapper sends the `Op` through the inner `Do`, whose premise
is on the `Op`'s key, and an option may change it; #101 item 8, ord-pr, 2026-12-21). -/
def kvOrdGet (w : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (R : Int → IProp GF) (V : IProp GF) :
    IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (key : GoString) (opts_sl : GoSlice)
        (opts : List (OpFull → OpFull)) (Rs : IProp GF) (Q : KVState → IProp GF),
      {{ levelTok 0 ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd ∗ optsAtRes opts_sl opts Rs ∗ Rs ∗
          sortNamesIf (opGetModel key opts).base.sortSet ∗
          ⌜¬ opGetPanics opts ∧ (opGetModel key opts).t = W64 1 ∧ (opGetModel key opts).key ≠ [] ∧
            sortValid (opGetModel key opts) = true ∧ opSizeOk ((opGetModel key opts).pfx pfx) ∧
            (rangeWireOf ((opGetModel key opts).pfx pfx)).base.serializable = false⌝ ∗
          □ (∀ prev : Int, □ R prev -∗
            AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
              <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ ordQ R V prev (fun σ => (σ.rev : Int)) Q σ }>) }}
        (App (App (App (Val #(methods w.ty go!"Get" w.v)) (Val #(GoInterface.ok ctx))) (Val #key))
          (Val #opts_sl))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ Rs ∗
          (getOutV γ pfx (opGetModel key opts) Q resp err ∨ (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ □ V)) }})

instance kvOrdGet_persistent (w : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (R : Int → IProp GF)
    (V : IProp GF) : Persistent (kvOrdGet (GF := GF) w pfx γ R V) := by
  unfold kvOrdGet; infer_instance

/-- **A transaction builder of the ordering view** (`t`, with abstract state `B`): `If`, `Then`, `Else` as the inner
view's builder (`txnViewSpec`); `Commit` sends the prefixed transaction through the inner `Do`, its update given the
floor `prev` the call read and checked at the answer's revision (`ordQ`, `txnRevOf`): the inner view's answer
(`txnOutV`), or the violation function's error with `V`. -/
def txnOrdSpec (t : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool)
    (R : Int → IProp GF) (V : IProp GF) (B : TxnBuild → IProp GF) : IProp GF :=
  iprop(
    (□ ∀ (b : TxnBuild) (sl : GoSlice) (ms : List CmpModel),
      {{ B b ∗ cmpsAt sl ms ∗ ⌜b.cif = false ∧ b.cthen = false ∧ b.celse = false ∧
            ∀ m ∈ ms, cmpSizeOk (m.pfx pfx)⌝ }}
        (App (Val #(methods t.ty go!"If" t.v)) (Val #sl))
      {{ RET #(GoInterface.ok t);
          B { b with model := { b.model with cmps := b.model.cmps ++ ms }, cif := true } }}) ∗
    (□ ∀ (b : TxnBuild) (sl : GoSlice) (ts : List OpT) (ops : List TxnOp),
      {{ B b ∗ opsTAt sl ts ∗ ⌜OpT.txnOps ts = some ops ∧ b.cthen = false ∧ b.celse = false ∧
            OpT.pfxSizeOkL pfx ts⌝ }}
        (App (Val #(methods t.ty go!"Then" t.v)) (Val #sl))
      {{ RET #(GoInterface.ok t);
          B { b with model := { b.model with thenOps := b.model.thenOps ++ ops }, cthen := true } }}) ∗
    (□ ∀ (b : TxnBuild) (sl : GoSlice) (ts : List OpT) (ops : List TxnOp),
      {{ B b ∗ opsTAt sl ts ∗ ⌜OpT.txnOps ts = some ops ∧ b.celse = false ∧ OpT.pfxSizeOkL pfx ts⌝ }}
        (App (Val #(methods t.ty go!"Else" t.v)) (Val #sl))
      {{ RET #(GoInterface.ok t);
          B { b with model := { b.model with elseOps := b.model.elseOps ++ ops }, celse := true } }}) ∗
    (□ ∀ (b : TxnBuild) (Q : KVState → IProp GF),
      {{ levelTok 0 ∗ B b ∗
          (∀ prev : Int, □ R prev -∗ commitPreV γ wl dup (txnWireOf (b.model.pfx pfx))
            (ordQ R V prev (txnRevOf (txnWireOf (b.model.pfx pfx))) Q)) }}
        (App (Val #(methods t.ty go!"Commit" t.v)) (Val #()))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
          (txnOutV γ dup pfx b.model Q resp err ∨ (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ □ V)) }}))

instance txnOrdSpec_persistent (t : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl)
    (dup : Bool) (R : Int → IProp GF) (V : IProp GF) (B : TxnBuild → IProp GF) :
    Persistent (txnOrdSpec t pfx γ wl dup R V B) := by
  unfold txnOrdSpec; infer_instance

/-- **The ordering view's `Txn`** (a part of `kvOrdAt`). -/
def kvOrdTxn (w : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool)
    (R : Int → IProp GF) (V : IProp GF) : IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
      {{ ctxOk ctx cd ∗ ctxErrClient ctx cd }}
        (App (Val #(methods w.ty go!"Txn" w.v)) (Val #(GoInterface.ok ctx)))
      {{ (t : GoInterfaceOk), RET #(GoInterface.ok t);
          ∃ B : TxnBuild → IProp GF, B TxnBuild.empty ∗ txnOrdSpec t pfx γ wl dup R V B }})

instance kvOrdTxn_persistent (w : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl)
    (dup : Bool) (R : Int → IProp GF) (V : IProp GF) : Persistent (kvOrdTxn (GF := GF) w pfx γ wl dup R V) := by
  unfold kvOrdTxn; infer_instance

/-- **The `clientv3.KV` value `w` is an ordering view of etcd's KV `γ` under `pfx`** (see the file header): the
inner view's `Put`, `Delete` and `Do` (`kvViewPut`, `kvViewDelete`, `kvViewDo`: unchecked), and the checked `Get`
and `Txn` (`kvOrdGet`, `kvOrdTxn`) at the floor `R` and the violation function's precondition `V`. -/
def kvOrdAt (w : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool)
    (R : Int → IProp GF) (V : IProp GF) : IProp GF :=
  iprop(kvViewPut w pfx γ wl dup ∗ kvViewDelete w pfx γ wl dup ∗ kvViewDo w pfx γ wl dup ∗
    kvOrdGet w pfx γ R V ∗ kvOrdTxn w pfx γ wl dup R V)

instance kvOrdAt_persistent (w : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl)
    (dup : Bool) (R : Int → IProp GF) (V : IProp GF) : Persistent (kvOrdAt (GF := GF) w pfx γ wl dup R V) := by
  unfold kvOrdAt; infer_instance

end defs

end client

end EtcdGrove
end Perennial
