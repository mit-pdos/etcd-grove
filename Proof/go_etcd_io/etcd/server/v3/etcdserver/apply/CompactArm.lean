/- I-L. Apply-side ownership for ordinary and shared-writer compaction. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

namespace apply

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open srvApi mvcc.api

/-- With the ordinary backend Apply retains the whole quarter. -/
theorem cmpOwn_plain (E : AEnv GF) (c : Int) (h : E.PrB = fun _ _ => iprop(True)) :
    cmpOwn E c = iprop(mvccOpen E.γ ∗ crOwn E.γs c) := by
  unfold cmpOwn cmpRight cmpUseLoan
  rw [ite_eq_left h]
  rfl

theorem cmpRight_agree (loan : Bool) (E : AEnv GF) (L : mvcc.Log) (c c' : Int) :
    wStQ E.γs E.stq L c ∗ cmpRight loan E c' ⊢
      ⌜c = c'⌝ ∗ wStQ E.γs E.stq L c ∗ cmpRight loan E c' := by
  unfold wStQ cmpRight
  iintro ⟨⟨Hs,Hc⟩,Hcr⟩
  icombine Hc Hcr gives %h
  iframe Hs Hc Hcr
  ipureintro; exact h.2

end lemmas

end apply

end EtcdGrove
end Perennial
