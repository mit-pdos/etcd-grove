/- Match the transaction reply with the branch chosen by the server and
   supply the proxy's cache calls for comparisons and top-level writes. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.WriteDispatchLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy)

/-- Direct ranges need a cache Add contract. Nested transactions only
require the response tag, since the proxy skips their contents. -/
def txnCachePair : txn.TxnOpW → OpRespM → Prop
  | .put _, .put .. | .delete _, .delete .. | .txn .., .txn .. => True
  | _, _ => False

def txnCacheAligned (ts es : List txn.TxnOpW) (m : TxnRespM) : Prop :=
  List.Forall₂ txnCachePair (if m.succeeded then ts else es) m.resps

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

/-- Size takes the cache and LRU reader locks. The handler lends the
same thread permission that it uses separately for the member call. -/
def txnInvalidator (c : GoInterfaceOk) : IProp GF :=
  iprop(□ ((∀ (k e : GoSlice) (key last : GoString),
    {{ k ↦*□ key ∗ e ↦*□ last }}
      (App (App (Val #(methods c.ty go!"Invalidate" c.v)) (Val #k)) (Val #e))
    {{ RET #(); True }}) ∗
    ({{ levelTok 0 }} (App (Val #(methods c.ty go!"Size" c.v)) (Val #()))
      {{ (n : w64), RET #n; levelTok 0 }})))

instance (c : GoInterfaceOk) : Persistent (txnInvalidator (GF := GF) c) := by
  unfold txnInvalidator
  infer_instance

private theorem aligned_atEach :
    ∀ (ss : List Loc) (rs : List RespOpC) (ops : List txn.TxnOpW),
    List.Forall₂ txnCachePair ops (respOpsToM rs) →
    respOpsRoC (GF := GF) ss rs ⊢ atEach
      (fun s o => iprop(∃ r : RespOpC, ⌜txnCachePair o (respOpToM r)⌝ ∗ respOpRoC s r)) ss ops
  | [], [], ops, ha => by
    simp only [respOpsToM] at ha
    cases ha
    unfold atEach
    iintro -
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %p %x %hp
    simp at hp
  | s :: ss, r :: rs, ops, ha => by
    simp only [respOpsToM] at ha
    cases ha with
    | cons hp ht =>
      simp only [respOpsRoC]
      iintro ⟨#Hr, #Hrs⟩
      ihave #Ht := aligned_atEach ss rs _ ht $$ Hrs
      iunfold atEach at Ht
      icases Ht with ⟨%hlen, #Hall⟩
      unfold atEach
      isplitr
      · ipureintro; simp [hlen]
      imodintro
      iintro %i %p %x %hs %ho
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs ho
        subst p; subst x
        iexists r
        iframe Hr
        ipureintro; exact hp
      | succ i =>
        iapply Hall $$ %i %p %x %(by simpa using hs) %(by simpa using ho)
  | [], _ :: _, _, _ => by simp only [respOpsRoC]; iintro H; iexfalso; iexact H
  | _ :: _, [], _, _ => by simp only [respOpsRoC]; iintro H; iexfalso; iexact H

private theorem cacheStep_of_pair (c : GoInterfaceOk) (q s : Loc)
    (op : txn.TxnOpW) (r : RespOpC) (ha : txnCachePair op (respOpToM r)) :
    txnInvalidator (GF := GF) c ∗ respOpRoC s r ⊢ txnCacheStep c q s iprop(True) op := by
  cases op <;> rcases r with ⟨_ | (_ | _ | _ | _), uf⟩ <;>
    simp only [respOpToM, txnCachePair] at ha <;> try contradiction
  all_goals
    simp only [txnCacheStep, respOpRoC, respOpURo, txnInvalidator]
    iintro ⟨⟨#Hinv, -⟩, ⟨-, ⟨%iv, #Hfield, %w, %p, %hw, -⟩, -⟩⟩
    obtain ⟨rfl, -⟩ := hw
  · iexists w, iprop(True)
    isplitr
    · iExactEq Hfield; rfl
    isplitr
    · itrivial
    iintro %k !> %Φ ⟨-, #Hk⟩ HΦ
    ihave #Hnil := ownSlice_nil (V := w8) (GF := GF) DFrac.discard
    iapply Hinv $$ %k %slice.nil %_ %_ [$Hk $Hnil] HΦ
  · iexists w, iprop(True)
    isplitr
    · iExactEq Hfield; rfl
    isplitr
    · itrivial
    iintro %k %e !> %Φ ⟨-, #Hk, #He⟩ HΦ
    iapply Hinv $$ %k %e %_ %_ [$Hk $He] HΦ
  · iexists w
    isplitr
    · iExactEq Hfield; rfl
    itrivial

/-- The invalidator can be called independently at each comparison and
write. Frame the caller's resource through the two loops and the Size call. -/
theorem txnSuccess_of_send (p q : Loc) (c : GoInterfaceOk) (n : Nat)
    (cs : List CmpModel) (ts es : List txn.TxnOpW) (out : Loc) (m : TxnRespM)
    (Q : IProp GF) (ha : txnCacheAligned ts es m)
    (hq : Q ⊢ levelTok 0 ∗ (levelTok 0 -∗ Q)) :
    p.[kvProxy, go!"cache"] ↦□ GoInterface.ok c ∗ txnInvalidator c ∗ txnRespSend out m ∗ Q ⊢
      txnSuccess p q c n cs ts es out Q := by
  iintro ⟨#Hcache, #Hinv, Hsend, HQ⟩
  iunfold txnRespSend at Hsend
  icases Hsend with ⟨%t, #Ht, %hm⟩
  obtain ⟨rfl, -⟩ := hm
  rcases t with ⟨h, ok, rs, uf⟩
  simp only [txnCacheAligned, txnRespToM] at ha
  isimp only [txnRespRoC] at Ht
  icases Ht with ⟨-, ⟨%ph, %sl, %ss, -, -, #Hok, #Hf, #Hsl, #Hrs⟩, -⟩
  ihave #Hr := aligned_atEach ss rs _ ha $$ Hrs
  iunfold atEach at Hr
  icases Hr with ⟨%hlen, #Hlookup⟩
  ihave #Hinv' := Hinv
  iunfold txnInvalidator at Hinv'
  icases Hinv' with ⟨#Hinvalidate, #Hsize⟩
  unfold txnSuccess
  iexists ok, sl, (fun _ => iprop(True)), Q
  iframe Hok Hf
  isplitr
  · itrivial
  isplitr
  · iintro !> %i %m %k %e - !> %Φ ⟨-, #Hk, #He⟩ HΦ
    iapply Hinvalidate $$ %k %e %m.key %m.rangeEnd [$Hk $He] HΦ
  isplitl [HQ]
  · iintro %reqs %qs - - - Hat
    iunfold atEach at Hat
    icases Hat with ⟨%hqs, -⟩
    unfold txnCacheCalls
    iexists c, ss, (fun _ => iprop(True))
    iframe Hcache Hsl
    isplitr
    · ipureintro; exact hlen.trans hqs.symm
    isplitr
    · itrivial
    isplitr
    · iintro !> %i %a %s %o - %hs %ho -
      icases Hlookup $$ %i %s %o %hs %ho with ⟨%r, %hp, #Hr⟩
      iapply cacheStep_of_pair c a s o r hp $$ [$Hinv $Hr]
    iintro -
    iexact HQ
  iintro !> %Φ HQ HΦ
  icases hq $$ HQ with ⟨Ht, Hrestore⟩
  iapply Hsize $$ Ht
  inext
  iintro %size Ht
  iapply HΦ
  iapply Hrestore $$ Ht

end Perennial.EtcdGrove.grpcproxy
