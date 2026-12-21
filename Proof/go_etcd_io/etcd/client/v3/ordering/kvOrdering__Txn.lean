/-
Proof of `Spec/go_etcd_io/etcd/client/v3/ordering/kvOrdering__Txn.lean` (#101 item 8, 2026-12-21). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.ordering.kvOrdering__Txn
public import Spec.go_etcd_io.etcd.client.v3.ordering.txnOrdering__If
public import Spec.go_etcd_io.etcd.client.v3.ordering.txnOrdering__Then
public import Spec.go_etcd_io.etcd.client.v3.ordering.txnOrdering__Else
public import Spec.go_etcd_io.etcd.client.v3.ordering.txnOrdering__Commit

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client ordering

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.ordering.Assumptions]

theorem kvOrdering.Txn.wp_proof
    (wp_If : txnOrdering.If.spec (GF := GF) (hG := hG))
    (wp_Then : txnOrdering.Then.spec (GF := GF) (hG := hG))
    (wp_Else : txnOrdering.Else.spec (GF := GF) (hG := hG))
    (wp_Commit : txnOrdering.Commit.spec (GF := GF) (hG := hG)) :
    kvOrdering.Txn.spec (GF := GF) (hG := hG) := by
  intro kv v p γ wl dup R V
  iintro ⟨#Hpk, #Hcl, #Hobj⟩
  ihave #Hobj2 := Hobj
  iunfold ordObj at Hobj2
  icases Hobj2 with ⟨#HKV, #Hview, -, -⟩
  iunfold kvViewAt at Hview
  icases Hview with ⟨-, -, -, -, #HT⟩
  iunfold kvOrdTxn
  iintro !> %ctx %cd %Φ !> ⟨#Hctx, #Hce⟩ HΦ
  dsimp only
  wp_method_call
  wp_call
  wp_auto
  iunfold kvViewTxn at HT
  wp_apply HT $$ %ctx %cd [] as %t ⟨%B', HB0, #Hts⟩
  · iframe #
  iapply wp_fupd
  try wp_auto
  wp_apply wp_slice_literal (l := ([] : List go_etcd_io.etcd.client.v3.Cmp))
  isplitr
  · ipureintro; rfl
  iintro %csl ⟨Hcs0, -⟩
  ipersist Hcs0
  try wp_auto
  wp_apply wp_slice_literal (l := ([] : List go_etcd_io.etcd.client.v3.Op))
  isplitr
  · ipureintro; rfl
  iintro %tsl ⟨Hts0, -⟩
  ipersist Hts0
  try wp_auto
  wp_apply wp_slice_literal (l := ([] : List go_etcd_io.etcd.client.v3.Op))
  isplitr
  · ipureintro; rfl
  iintro %esl ⟨Hes0, -⟩
  ipersist Hes0
  try wp_auto
  wp_alloc tp as Htp
  try wp_auto
  iStructNamed Htp
  ipersist Txn
  ipersist kvOrdering
  ipersist ctx
  imod sync.init_Mutex iprop(True) ⊤ _ $$ mu [] with ⟨%γm, #Hmu⟩
  · inext; itrivial
  imodintro
  iapply HΦ
  iexists (txnOrdB tp kv t v p γ wl dup R V B')
  isplitl [HB0 cmps thenOps elseOps]
  · iunfold txnOrdB
    isplitr; · iexact Txn
    isplitr; · iexact kvOrdering
    isplitr; · iexists ctx, cd; iframe #
    isplitr; · iexists γm; iexact Hmu
    isplitr; · iexact Hobj
    isplitr; · iexact Hts
    isplitl [HB0]; · iexact HB0
    iexists _, _, _, [], []
    iframe cmps thenOps elseOps
    isplitr
    · iunfold cmpsAt
      iexists []
      iframe #
      isplitr; · ipureintro; rfl
      imodintro
      iintro %i %c %m %Hc %Hm
      simp at Hc
    isplitr
    · iunfold opsTAt
      iexists []
      iframe #
      unfold opListAtC; itrivial
    isplitr
    · iunfold opsTAt
      iexists []
      iframe #
      unfold opListAtC; itrivial
    ipureintro
    simp [TxnBuild.empty, TxnModel.empty, OpT.txnOps, OpT.pfxSizeOkL]
  iunfold txnOrdSpec
  isplitr
  · iintro !> %b %sl %ms %Ψ !> ⟨HB, #Hcs, %Hok⟩ HΨ
    wp_apply wp_If tp kv t v p γ wl dup R V B' b sl ms $$ [$HB] as HB
    · iframe #; ipureintro; exact Hok
    iapply HΨ $$ HB
  isplitr
  · iintro !> %b %sl %ts %ops %Ψ !> ⟨HB, #Hos, %Hok⟩ HΨ
    wp_apply wp_Then tp kv t v p γ wl dup R V B' b sl ts ops $$ [$HB] as HB
    · iframe #; ipureintro; exact Hok
    iapply HΨ $$ HB
  isplitr
  · iintro !> %b %sl %ts %ops %Ψ !> ⟨HB, #Hos, %Hok⟩ HΨ
    wp_apply wp_Else tp kv t v p γ wl dup R V B' b sl ts ops $$ [$HB] as HB
    · iframe #; ipureintro; exact Hok
    iapply HΨ $$ HB
  · iintro !> %b %Q %Ψ !> ⟨Hlt, HB, Hpre⟩ HΨ
    wp_apply wp_Commit tp kv t v p γ wl dup R V B' b Q $$ [$Hlt $HB $Hpre] as %resp %err ⟨Hlt, Hout⟩
    · iframe #
    iapply HΨ
    iframe

end proof

end EtcdGrove
end Perennial
