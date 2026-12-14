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

/-- I-L. Each half of the compaction right is an eighth of the revision. -/
def cmpLoanHalf (E : AEnv GF) (c : Int) : IProp GF :=
  ghostVar E.γs.cr (1 : Qp).half.half.half c

def cmpShare (loan : Bool) : Qp :=
  if loan = false then (1 : Qp).half.half else (1 : Qp).half.half.half

def cmpRight (loan : Bool) (E : AEnv GF) (c : Int) : IProp GF :=
  ghostVar E.γs.cr (cmpShare loan) c

/-- I-L. With a shared writer, a successful Compact borrows the second half
of the right from the hook. The caller puts the new revision back after the
physical write. Errors leave the initial resource untouched. -/
def cmpCS (loan : Bool) (E : AEnv GF) (P Pre Q Post : IProp GF)
    (BL : Loc → backend.RView → IProp GF) (rev : w64) : IProp GF :=
  if loan = false then csContractA P E.f Pre Q Post BL
  else iprop(Pre ∗ ⌜E.f ≠ func.nil⌝ ∗ ∃ c : Int,
    mvcc.api.hookRun P E.f Pre iprop(Q ∗ cmpLoanHalf E c) BL ∗
      (⌜c < sint.Z rev⌝ -∗ Q ∗ cmpLoanHalf E (sint.Z rev) ={⊤}=∗ P ∗ Post))

theorem cmpRight_agree (loan : Bool) (E : AEnv GF) (L : mvcc.Log) (c c' : Int) :
    wStQ E.γs E.stq L c ∗ cmpRight loan E c' ⊢
      ⌜c = c'⌝ ∗ wStQ E.γs E.stq L c ∗ cmpRight loan E c' := by
  unfold wStQ cmpRight
  iintro ⟨⟨Hs,Hc⟩,Hcr⟩
  icombine Hc Hcr gives %h
  iframe Hs Hc Hcr
  ipureintro; exact h.2

def mPreCmp (loan : Bool) (E : AEnv GF) (c : Chain) (a : GoInterface) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (log : mvcc.Log) (rev : w64) (Pre Q Post : IProp GF) : IProp GF :=
  iprop((∃ cr : Int, wStQ E.γs E.stq log cr) ∗ leasesLive E (mvcc.stateAfter log) ∗ E.RD ∗
    chainRes c a info ∗
    ∃ B : mvcc.KBReal, mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ E.BkTie B ∗
      cmpCS loan E (E.Pk B) Pre Q Post (bkRd B) rev)

def cmpOwnAt (loan : Bool) (E : AEnv GF) (c : Int) : IProp GF :=
  iprop(mvccOpen E.γ ∗ cmpRight loan E c)

end lemmas

end apply

end EtcdGrove
end Perennial
