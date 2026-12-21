/- Both the final key check in Lock and the sorted range in waitDeletes are
linearizable. Neither needs a map of values outside the requested range. -/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvMutex

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.concurrency

open Iris Iris.BI Iris.ProofMode

theorem lastCreateOp_exact (pfx : GoString) (n : w64) : (lastCreateOp pfx n).getExact := by
  by_cases h : pfx = [] <;> simp [lastCreateOp, OpFull.getExact, op_simps, h] <;> word

theorem keyOp_exact (key : GoString) : (keyOp key).getExact := by
  change (keyOp []).getExact
  unfold OpFull.getExact
  decide

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF] [go.Semantics]

def isQueueKV (kv : GoInterfaceOk) (pfx : GoString) : IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (key : GoString)
      (sl : GoSlice) (gs : List (OpFull → OpFull)) (lo : w64),
    {{ levelTok 0 ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ optsAt sl gs ∗
        etcdReached lo ∗
        ⌜¬ opGetPanics gs ∧ (opGetModel key gs).t = W64 1 ∧
          (opGetModel key gs).getExact ∧ (opGetModel key gs).base.serializable = false ∧
          opSizeOk (opGetModel key gs)⌝ }}
      (App (App (App (Val #(methods kv.ty go!"Get" kv.v)) (Val #(GoInterface.ok ctx)))
        (Val #key)) (Val #sl))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (kvGetResultR pfx lo (opGetModel key gs) resp err) }})

instance isQueueKV_persistent (kv : GoInterfaceOk) (pfx : GoString) :
    Persistent (isQueueKV (GF := GF) kv pfx) := by
  unfold isQueueKV; infer_instance

theorem isQueueKV_of_full (kv : GoInterfaceOk) (pfx : GoString) :
    isEtcdKV (GF := GF) kv pfx ⊢ isQueueKV kv pfx := by
  unfold isEtcdKV isQueueKV
  iintro #H !> %ctx %cs %key %sl %gs %lo %Φ !> ⟨Hl, #Hctx, #Hmd, #Hopts, #Hlo, %Hp⟩ HΦ
  ihave #Hg := H $$ %ctx %cs %key %sl %gs %lo
  iapply Hg $$ [Hl] [HΦ]
  · iframe Hl Hctx Hmd Hopts Hlo
    ipureintro; exact ⟨Hp.1, Hp.2.1, Hp.2.2.2.2⟩
  inext
  iintro %resp %err ⟨Hl, #Hr⟩
  iapply HΦ
  iframe Hl
  iunfold kvGetResult at Hr
  unfold kvGetResultR
  icases Hr with (%He | ⟨%He, %r, %m, #Hrev, #Hm, #Hreach, -, %Hle, #Hk⟩)
  · ileft; ipureintro; exact He
  iright
  isplitl []
  · ipureintro; exact He
  iexists r
  iframe Hrev Hreach
  isplitl []
  · ipureintro; exact Hle
  split
  · iexists m; iframe Hm Hk
  · iexact Hk

end Perennial.EtcdGrove.concurrency
