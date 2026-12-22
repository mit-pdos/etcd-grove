/-
**A request's context, as the read path uses it** (#101 item 7, the streamed range; ledger 2026-12-21
"stream context (1)"). Lean-first.

The read path's functions (`EtcdServer.RangeStream`'s callees: `traceutil.EnsureTrace`, the read index's
`LinearizableReadNotify`, `doSerialize`, `rangeStream`, `txn.Range`, mvcc's `rangeKeys`) use of their
context only `Done()`, `Err()` once `Done()` is closed (`select { case <-ctx.Done(): return ctx.Err() }`:
`read.go`'s `LinearizableReadNotify`, `kvstore_txn.go`'s `rangeKeys`), and `Value` at the keys they read
(`traceutil.TraceKey`: `traceutil.ctxTraceIs`; grpc's metadata and peer keys: `context.libCtxOk`, separate
premises). A unary request's context is a context of Perennial's model (`context.isContext`) or one whose
`Done()` is `nil` (`mvcc.txnCtx`'s `doneNil`); a stream handler's is etcd's wrapper (`srvCtxWeak`), whose
`Err()` read-locks an `RWMutex` (the caller lends `levelTok v3rpc.ctxErrLvl`) and may return
`rpctypes.ErrGRPCNoLeader` (`noLeaderErr`). `mvcc.reqCtx κ nd ctx cd` states the one invariant all of them
keep, parameterized by what differs (`κ : mvcc.CtxErrK`: the resource `Err()` borrows, `κ.tok`, and the
errors it returns once done, `κ.errIs`):

* `Done()` returns `nil` (a channel never ready), or the descriptor's Done channel
  (`context.isContextDone cd`), never closed if `nd` (`mvcc.neverDone cd`), and then, once that channel
  is closed (`ContextClosed cd.Done_gn`), `Err()`, lent `κ.tok`, returns a non-nil error of `κ.errIs`
  (`mvcc.ctxErrDone`), one `fmt` formats by its `Error()` (`fmtErrorOk`), and gives the token back.

Its two instances: `mvcc.ctxK` (`κ.tok = emp`, `κ.errIs = isCtxErr`), which every `isContext`
(`mvcc.reqCtx_of_isContext`), `txnCtx` (`mvcc.reqCtx_of_txnCtx`) and `rangeCtx` (`mvcc.reqCtx_of_rangeCtx`)
gives; and `mvcc.weakK` (`levelTok v3rpc.ctxErrLvl`, `isCtxErr ∨ noLeaderErr`), which `srvCtxWeak` gives
(`mvcc.reqCtx_of_srvCtxWeak`). A `*valueCtx` child keeps it (`mvcc.reqCtx_valueCtx`: its `Done`/`Err` are
promoted from its parent), and the auth store's `Done()` premise follows (`mvcc.reqCtx_ctxDoneAny`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.TxnRange
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-- **How a request context's `Err()` is paid for and what it returns once done**: the resource a
caller lends `Err()` (`tok`, given back) and the class of the non-nil errors it returns once the
context's Done channel is closed (`errIs`). -/
structure mvcc.CtxErrK [GooseExts] (GF : BundledGFunctors) where
  tok : IProp GF
  errIs : GoInterface → IProp GF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- **A context of Perennial's model** (`isContext`, or one whose `Done()` is `nil`): `Err()` borrows
nothing, and returns `Canceled`'s or `DeadlineExceeded`'s value once done (`isCtxErr`). -/
def mvcc.ctxK : mvcc.CtxErrK GF where
  tok := iprop(emp)
  errIs := context.isCtxErr

/-- **A stream handler's context** (`srvCtxWeak`, etcd's `*cancellableContext` and the contexts derived
from it): `Err()` borrows the level-4 token (`v3rpc.ctxErrLvl`: the wrapper's `RWMutex` reader slot), and
returns a context error or etcd's no-leader error once done (`srvCtxWeak`'s `"#HErrDone"`). -/
def mvcc.weakK : mvcc.CtxErrK GF where
  tok := levelTok v3rpc.ctxErrLvl
  errIs := fun err => iprop(context.isCtxErr err ∨ noLeaderErr err)

theorem mvcc.ctxK_tok : (mvcc.ctxK (GF := GF)).tok = iprop(emp) := rfl
theorem mvcc.ctxK_errIs : (mvcc.ctxK (GF := GF)).errIs = context.isCtxErr := rfl
theorem mvcc.weakK_tok : (mvcc.weakK (GF := GF)).tok = levelTok v3rpc.ctxErrLvl := rfl
theorem mvcc.weakK_errIs : (mvcc.weakK (GF := GF)).errIs =
    fun err => iprop(context.isCtxErr err ∨ noLeaderErr err) := rfl

/-- **`ctx.Err()` once the Done channel of `cd` is closed** (persistent): lent `κ.tok`, a non-nil error
of `κ.errIs` that `fmt` formats by its `Error()` (`fmtErrorOk`: what `rangeKeys`' `fmt.Errorf("...%w",
ctx.Err())` needs of it), the token given back. -/
def mvcc.ctxErrDone (κ : mvcc.CtxErrK GF) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    IProp GF :=
  iprop(□ ∀ Φ : val → IProp GF, context.ContextClosed cd.Done_gn -∗ κ.tok -∗
    ▷ (∀ err : GoInterface, ⌜err ≠ GoInterface.nil⌝ -∗ □ κ.errIs err -∗ EtcdGrove.fmtErrorOk err -∗
      κ.tok -∗ Φ #err) -∗
    WP (App (Val #(methods ctx.ty go!"Err" ctx.v)) (Val #())) {{ Φ }})

instance mvcc.ctxErrDone_persistent (κ : mvcc.CtxErrK GF) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) : Persistent (mvcc.ctxErrDone κ ctx cd) := by
  unfold mvcc.ctxErrDone; infer_instance

/-- **What a request context's `Done()` returns** (persistent): `nil`, or the Done channel of `cd`
(never closed if `nd`), after whose closing `Err()` behaves as `κ` says (`ctxErrDone`). -/
def mvcc.reqDone (κ : mvcc.CtxErrK GF) (nd : Bool) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (ch : GoChan) : IProp GF :=
  iprop(⌜ch = chan.nil⌝ ∨
    ((∃ γch, context.isContextDone cd ch γch) ∗ (if nd then mvcc.neverDone cd else iprop(True)) ∗
      mvcc.ctxErrDone κ ctx cd))

instance mvcc.reqDone_persistent (κ : mvcc.CtxErrK GF) (nd : Bool) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (ch : GoChan) :
    Persistent (mvcc.reqDone κ nd ctx cd ch) := by
  unfold mvcc.reqDone; cases nd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- **A request's context** `ctx`, described by `cd` (persistent; see the file header). Invariant:
`Done()` returns `nil` or `cd`'s Done channel, never closed if `nd`; once that channel is closed,
`Err()`, lent `κ.tok`, returns a non-nil error of `κ.errIs` (`reqDone`). -/
def mvcc.reqCtx (κ : mvcc.CtxErrK GF) (nd : Bool) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) : IProp GF :=
  iprop(□ ∀ Φ : val → IProp GF, ▷ (∀ ch : GoChan, mvcc.reqDone κ nd ctx cd ch -∗ Φ #ch) -∗
    WP (App (Val #(methods ctx.ty go!"Done" ctx.v)) (Val #())) {{ Φ }})

instance mvcc.reqCtx_persistent (κ : mvcc.CtxErrK GF) (nd : Bool) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) : Persistent (mvcc.reqCtx κ nd ctx cd) := by
  unfold mvcc.reqCtx; infer_instance

/-- **`ctxErrDone` as a Hoare triple** (`Err()` once the Done channel is closed). -/
theorem mvcc.ctxErrDone_wp (κ : mvcc.CtxErrK GF) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    mvcc.ctxErrDone κ ctx cd ⊢
      {{ context.ContextClosed cd.Done_gn ∗ κ.tok }}
        (App (Val #(methods ctx.ty go!"Err" ctx.v)) (Val #()))
      {{ (err : GoInterface), RET #err; ⌜err ≠ GoInterface.nil⌝ ∗ □ κ.errIs err ∗
          EtcdGrove.fmtErrorOk err ∗ κ.tok }} := by
  iintro #H
  unfold mvcc.ctxErrDone
  iintro !> %Φ ⟨#Hcl, Ht⟩ HΦ
  iapply H $$ Hcl Ht
  iintro !> %err %Hne #He #Hf Ht
  iapply HΦ
  iframe Ht
  isplitl []
  · ipureintro; exact Hne
  iframe #

/-- **A context of Perennial's model's `Err()` once done** (its `"#HErrDone"`). -/
theorem mvcc.ctxErrDone_of_isContext [_root_.Perennial.fmt.Assumptions] (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    context.isContext ctx cd ⊢ mvcc.ctxErrDone mvcc.ctxK ctx cd := by
  iintro #H
  unfold context.isContext context.isContextDef
  icases H with ⟨-, -, -, -, #HErrDone, -⟩
  unfold mvcc.ctxErrDone
  simp only [mvcc.ctxK_tok, mvcc.ctxK_errIs]
  iintro !> %Φ #Hcl Ht HΦ
  iapply HErrDone $$ Hcl
  iintro !> %err %Hty #He -
  have hne := context.isTypedErr_ne_nil Hty
  iapply HΦ $$ [] [] [] Ht
  · ipureintro; exact hne
  · imodintro; iexact He
  · cases err with
    | nil => exact absurd rfl hne
    | ok ii => iapply go_etcd_io.etcd.cache.v3.isCtxErr_fmtErrorOk ii $$ He

/-- **A context of Perennial's model is a request context** (at `ctxK`, never `nil`-Done). -/
theorem mvcc.reqCtx_of_isContext [_root_.Perennial.fmt.Assumptions] (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    context.isContext ctx cd ⊢ mvcc.reqCtx mvcc.ctxK false ctx cd := by
  iintro #H
  ihave #HE := mvcc.ctxErrDone_of_isContext ctx cd $$ H
  unfold context.isContext context.isContextDef
  icases H with ⟨-, #HDone, -⟩
  unfold mvcc.reqCtx
  iintro !> %Φ HΦ
  iapply HDone $$ []
  · itrivial
  iintro !> %ch %γch #Hd
  iapply HΦ
  unfold mvcc.reqDone
  iright
  isplitl []
  · iexists γch; iexact Hd
  simp only [Bool.false_eq_true, ↓reduceIte]
  isplitl []
  · itrivial
  iexact HE

/-- **A context whose `Done()` is `nil` is a request context** (any `κ`, `nd`, descriptor). -/
theorem mvcc.reqCtx_of_doneNil (κ : mvcc.CtxErrK GF) (nd : Bool) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    mvcc.doneNil ctx ⊢ mvcc.reqCtx κ nd ctx cd := by
  iintro #H
  iunfold mvcc.doneNil at H
  unfold mvcc.reqCtx
  iintro !> %Φ HΦ
  iapply H $$ []
  · itrivial
  iintro !> -
  iapply HΦ
  unfold mvcc.reqDone
  ileft; ipureintro; rfl

/-- **The txn package's context is a request context** (`txnCtx`: `doneNil` or `isContext`). -/
theorem mvcc.reqCtx_of_txnCtx [_root_.Perennial.fmt.Assumptions] (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    mvcc.txnCtx ctx cd ⊢ mvcc.reqCtx mvcc.ctxK false ctx cd := by
  iunfold mvcc.txnCtx
  iintro (#Hn | #Hc)
  · iapply mvcc.reqCtx_of_doneNil $$ Hn
  · iapply mvcc.reqCtx_of_isContext $$ Hc

/-- **A request context whose Done proposition never holds is one never done** (`nd` from `neverDone`;
`txnCtx_rangeCtx`'s step). -/
theorem mvcc.reqCtx_never (κ : mvcc.CtxErrK GF) (nd : Bool) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    mvcc.reqCtx κ false ctx cd ⊢ (if nd then mvcc.neverDone cd else iprop(True)) -∗
      mvcc.reqCtx κ nd ctx cd := by
  iintro #H #Hnd
  unfold mvcc.reqCtx
  iintro !> %Φ HΦ
  iapply H
  iintro !> %ch #Hd
  iapply HΦ
  unfold mvcc.reqDone
  icases Hd with (%Hn | ⟨#Hc, -, #HE⟩)
  · ileft; ipureintro; exact Hn
  · iright
    iframe Hc HE Hnd

/-- **A range read's context is a request context** (`rangeCtx todo`, at `nd = todo`). -/
theorem mvcc.reqCtx_of_rangeCtx [_root_.Perennial.fmt.Assumptions] (todo : Bool) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    mvcc.rangeCtx todo ctx cd ⊢ mvcc.reqCtx mvcc.ctxK todo ctx cd := by
  cases todo
  · simp only [mvcc.rangeCtx, Bool.false_eq_true, ↓reduceIte]
    iintro #H
    iapply mvcc.reqCtx_of_isContext $$ H
  · simp only [mvcc.rangeCtx, ↓reduceIte]
    iintro (#Hn | ⟨#Hc, #Hnd⟩)
    · iapply mvcc.reqCtx_of_doneNil $$ Hn
    · ihave #H := mvcc.reqCtx_of_isContext ctx cd $$ Hc
      iapply mvcc.reqCtx_never mvcc.ctxK true ctx cd $$ H
      simp only [↓reduceIte]
      iexact Hnd

/-- **A stream handler's context is a request context** (at `weakK`), given that `fmt` formats etcd's
no-leader error by its `Error()` (`v3rpc.noLeader_fmtErrorOk`, from `rpctypes`' package facts). -/
theorem mvcc.reqCtx_of_srvCtxWeak [_root_.Perennial.fmt.Assumptions] (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    srvCtxWeak ctx cd ⊢ (□ ∀ err : GoInterface, noLeaderErr err -∗ EtcdGrove.fmtErrorOk err) -∗
      mvcc.reqCtx mvcc.weakK false ctx cd := by
  iintro #H #Hnl
  unfold srvCtxWeak
  icases H with ⟨-, #HDone, -, -, #HErrDone, -⟩
  unfold mvcc.reqCtx
  iintro !> %Φ HΦ
  iapply HDone $$ []
  · itrivial
  iintro !> %ch %γch #Hd
  iapply HΦ
  unfold mvcc.reqDone
  iright
  isplitl []
  · iexists γch; iexact Hd
  simp only [Bool.false_eq_true, ↓reduceIte]
  isplitl []
  · itrivial
  unfold mvcc.ctxErrDone
  simp only [mvcc.weakK_tok, mvcc.weakK_errIs]
  iintro !> %Φ' #Hcl Ht HΦ'
  iapply HErrDone $$ Hcl Ht
  iintro !> %err %Hne #He Ht
  iapply HΦ' $$ [] [] [] Ht
  · ipureintro; exact Hne
  · imodintro; iexact He
  · icases He with (#Hc | #Hn)
    · cases err with
      | nil => exact absurd rfl Hne
      | ok ii => iapply go_etcd_io.etcd.cache.v3.isCtxErr_fmtErrorOk ii $$ Hc
    · iapply Hnl $$ Hn

/-- **`reqCtx` depends on the descriptor's `Done_gn` and `PDone` only** (a `WithValue` child's
descriptor is the parent's with other `Values`). -/
theorem mvcc.reqCtx_congr (κ : mvcc.CtxErrK GF) (nd : Bool) (ctx : GoInterfaceOk)
    (cd cd' : context.ContextDesc (IProp GF)) (h1 : cd.Done_gn = cd'.Done_gn)
    (h2 : cd.PDone = cd'.PDone) :
    mvcc.reqCtx κ nd ctx cd ⊢ mvcc.reqCtx κ nd ctx cd' := by
  iintro #H
  unfold mvcc.reqCtx
  iintro !> %Φ HΦ
  iapply H
  iintro !> %ch #Hd
  iapply HΦ
  unfold mvcc.reqDone
  icases Hd with (%Hn | ⟨⟨%γch, #Hc⟩, #Hnd, #HE⟩)
  · ileft; ipureintro; exact Hn
  iright
  isplitl []
  · iexists γch
    iapply context.isContextDone_congr cd cd' ch γch h1 h2 $$ Hc
  have hN : (if nd then mvcc.neverDone (GF := GF) cd else iprop(True)) =
      (if nd then mvcc.neverDone cd' else iprop(True)) := by
    unfold mvcc.neverDone; rw [h2]
  have hE : mvcc.ctxErrDone κ ctx cd = mvcc.ctxErrDone κ ctx cd' := by
    unfold mvcc.ctxErrDone; rw [h1]
  rw [← hN, ← hE]
  iframe Hnd HE

/-- **A `*valueCtx` over a request context is one** (`Done()` and `Err()` are promoted from the embedded
parent, Perennial's `wp_valueCtx_Done`/`wp_valueCtx_Err`), at any descriptor with the parent's Done names
and proposition. -/
theorem mvcc.reqCtx_valueCtx (κ : mvcc.CtxErrK GF) (nd : Bool) (q : Loc) (p : GoInterfaceOk)
    (cd cd' : context.ContextDesc (IProp GF)) (h1 : cd.Done_gn = cd'.Done_gn)
    (h2 : cd.PDone = cd'.PDone) :
    _root_.Perennial.context.vctxField q ↦□ (GoInterface.ok p) ∗ mvcc.reqCtx κ nd p cd ⊢
      mvcc.reqCtx κ nd
        (interface.mk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q) cd' := by
  iintro ⟨#Hf, #H⟩
  iapply mvcc.reqCtx_congr κ nd _ cd cd' h1 h2
  unfold mvcc.reqCtx
  iintro !> %Φ HΦ
  iapply _root_.Perennial.context.wp_valueCtx_Done q p $$ Hf
  iapply H
  iintro !> %ch #Hd
  iapply HΦ
  unfold mvcc.reqDone
  icases Hd with (%Hn | ⟨#Hc, #Hnd, #HE⟩)
  · ileft; ipureintro; exact Hn
  iright
  iframe Hc Hnd
  unfold mvcc.ctxErrDone
  iintro !> %Φ' #Hcl Ht HΦ'
  iapply _root_.Perennial.context.wp_valueCtx_Err q p $$ Hf
  iapply HE $$ Hcl Ht HΦ'

/-- **`reqCtx` as a Hoare triple of `Done()`** (what `select` on `ctx.Done()` takes). -/
theorem mvcc.reqCtx_Done (κ : mvcc.CtxErrK GF) (nd : Bool) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    mvcc.reqCtx κ nd ctx cd ⊢
      {{ True }} (App (Val #(methods ctx.ty go!"Done" ctx.v)) (Val #()))
      {{ (ch : GoChan), RET #ch; mvcc.reqDone κ nd ctx cd ch }} := by
  iintro #H
  unfold mvcc.reqCtx
  iintro !> %Φ - HΦ
  iapply H
  iexact HΦ

/-- **A request context's `Done()` is one the auth store may select on** (`auth.ctxDoneAny`). -/
theorem mvcc.reqCtx_ctxDoneAny (κ : mvcc.CtxErrK GF) (nd : Bool) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    mvcc.reqCtx κ nd ctx cd ⊢ auth.ctxDoneAny ctx := by
  iintro #H
  unfold auth.ctxDoneAny
  iintro !> %Φ !> - HΦ
  unfold mvcc.reqCtx
  iapply H
  iintro !> %ch #Hd
  iapply HΦ
  unfold mvcc.reqDone
  icases Hd with (%Hn | ⟨⟨%γch, #Hc⟩, -⟩)
  · ileft; ipureintro; exact Hn
  · iright
    iexists cd, γch
    iexact Hc

end defs

end EtcdGrove
end Perennial
