/- The two recipes need four transaction shapes. Restrict Commit to those
shapes so a caller can prove its own invariant at each write. -/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.QueueGet
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvElection

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.concurrency

open Iris Iris.BI Iris.ProofMode

inductive contenderTxn : TxnModel → Prop
  | acquire (pfx k id) : contenderTxn (acquireTxn pfx k id)
  | campaign (k v id) : contenderTxn (campaignTxn k v id)
  | proclaim (k c v id) : contenderTxn (proclaimTxn k c v id)
  | resign (k c) : contenderTxn (resignTxn k c)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF] [go.Semantics]

def contenderBuilder (t : GoInterfaceOk) (pfx : GoString) (B : TxnBuild → IProp GF) : IProp GF :=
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
    (□ ∀ (b : TxnBuild) (lo : w64),
      {{ levelTok 0 ∗ B b ∗ etcdReached lo ∗ ⌜b.model.Under pfx ∧ txnSizeOk b.model ∧ contenderTxn b.model⌝ }}
        (App (Val #(methods t.ty go!"Commit" t.v)) (Val #()))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (txnCommitResultTok pfx lo b.model resp err) }}) ∗
    (□ ∀ (b : TxnBuild),
      {{ levelTok 0 ∗ B b ∗ ⌜txnSizeOk b.model ∧ contenderTxn b.model⌝ }}
        (App (Val #(methods t.ty go!"Commit" t.v)) (Val #()))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (txnAnyResult resp err) }}))

instance contenderBuilder_persistent (t : GoInterfaceOk) (pfx : GoString)
    (B : TxnBuild → IProp GF) : Persistent (contenderBuilder t pfx B) := by
  unfold contenderBuilder; infer_instance

def isContenderTxnKV (kv : GoInterfaceOk) (pfx : GoString) : IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)),
    {{ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
      (App (Val #(methods kv.ty go!"Txn" kv.v)) (Val #(GoInterface.ok ctx)))
    {{ (t : GoInterfaceOk), RET #(GoInterface.ok t);
        ∃ B : TxnBuild → IProp GF, B TxnBuild.empty ∗ contenderBuilder t pfx B }})

instance isContenderTxnKV_persistent (kv : GoInterfaceOk) (pfx : GoString) :
    Persistent (isContenderTxnKV (GF := GF) kv pfx) := by
  unfold isContenderTxnKV; infer_instance

theorem isContenderTxnKV_of_full (kv : GoInterfaceOk) (pfx : GoString) :
    isEtcdTxnKV (GF := GF) kv pfx ⊢ isContenderTxnKV kv pfx := by
  unfold isEtcdTxnKV isContenderTxnKV
  iintro #H !> %ctx %cs %Φ !> Hpre HΦ
  ihave #HT := H $$ %ctx %cs
  iapply HT $$ Hpre [HΦ]
  inext
  iintro %t ⟨%B, HB, #Hs⟩
  iapply HΦ
  iexists B
  iframe HB
  iunfold txnBuilderSpec at Hs
  icases Hs with ⟨#Hif, #Hthen, #Helse, #Hcom, #Hany⟩
  iunfold contenderBuilder
  iframe Hif Hthen Helse
  isplitr
  · iintro !> %b %lo %Ψ !> ⟨Hl, Hb, #Hlo, %Hu⟩ HΨ
    ihave #Hc := Hcom $$ %b %lo
    iapply Hc $$ [Hl Hb] HΨ
    iframe Hl Hb Hlo
    ipureintro; exact ⟨Hu.1, Hu.2.1⟩
  iintro !> %b %Ψ !> ⟨Hl, Hb, %Hu⟩ HΨ
  ihave #Hc := Hany $$ %b
  iapply Hc $$ [Hl Hb] HΨ
  iframe Hl Hb
  ipureintro; exact Hu.1

/-- Unlock supplies an actual delete operation, even after applying options. -/
def isContenderDeleteKV (kv : GoInterfaceOk) (pfx : GoString) : IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (key : GoString)
      (sl : GoSlice) (gs : List (OpFull → OpFull)) (lo : w64),
    {{ levelTok 0 ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ optsAt sl gs ∗
        etcdReached lo ∗
        ⌜¬ opDeletePanics key gs ∧
          KeyRangeUnder pfx (opDeleteModel key gs).key (opDeleteModel key gs).base.rangeEnd ∧
          (opDeleteModel key gs).t = W64 3 ∧ opSizeOk (opDeleteModel key gs)⌝ }}
      (App (App (App (Val #(methods kv.ty go!"Delete" kv.v)) (Val #(GoInterface.ok ctx)))
        (Val #key)) (Val #sl))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (deleteResult pfx lo (opDeleteModel key gs) err) }})

instance isContenderDeleteKV_persistent (kv : GoInterfaceOk) (pfx : GoString) :
    Persistent (isContenderDeleteKV (GF := GF) kv pfx) := by
  unfold isContenderDeleteKV; infer_instance

theorem isContenderDeleteKV_of_full (kv : GoInterfaceOk) (pfx : GoString) :
    isEtcdDeleteKV (GF := GF) kv pfx ⊢ isContenderDeleteKV kv pfx := by
  unfold isEtcdDeleteKV isContenderDeleteKV
  iintro #H !> %ctx %cs %key %sl %gs %lo %Φ !> ⟨Hl, #Hctx, #Hmd, #Hopts, #Hlo, %Hp⟩ HΦ
  ihave #Hd := H $$ %ctx %cs %key %sl %gs %lo
  iapply Hd $$ [Hl] HΦ
  iframe Hl Hctx Hmd Hopts Hlo
  ipureintro; exact ⟨Hp.1, Hp.2.1, Hp.2.2.2⟩

variable [go_etcd_io.etcd.client.v3.concurrency.Assumptions]

/-- The client operations shared by Lock and Campaign. The retry loop
receives its watch contract separately through waitDeletes.specAt. -/
def contenderOps (cl : Loc) (pfx : GoString) : IProp GF :=
  iprop(∃ (kv cctx : GoInterfaceOk) (ccs : context.ContextDesc (IProp GF)),
    clientKVAddr cl ↦□ GoInterface.ok kv ∗
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"ctx" cl ↦□ GoInterface.ok cctx ∗
    context.isContext cctx ccs ∗ metadata.outgoingCtxOkC cctx ∗
    isQueueKV kv pfx ∗ isContenderTxnKV kv pfx ∗ isContenderDeleteKV kv pfx)

theorem contenderOps_full (cl : Loc) (pfx : GoString) :
    isEtcdMutexClient (GF := GF) cl pfx ⊢ contenderOps cl pfx := by
  unfold isEtcdMutexClient contenderOps
  iintro ⟨%kv, %w, %ctx, %cs, #Hkv, -, #Hf, #Hctx, #Hmd, #Hg, #Ht, #Hd, -⟩
  iexists kv, ctx, cs
  iframe Hkv Hf Hctx Hmd
  isplitl []
  · iapply isQueueKV_of_full $$ Hg
  isplitl []
  · iapply isContenderTxnKV_of_full $$ Ht
  iapply isContenderDeleteKV_of_full $$ Hd

end Perennial.EtcdGrove.concurrency
