/-
The proof of `Serve`: a goroutine per connection, each with a permit of the channels; on the way out the listeners are told,
the goroutines awaited, and each channel closed and drained.
-/
module

public import Spec.github_com.soheilhy.cmux.cMux__Serve
public import Spec.github_com.soheilhy.cmux.cMux__serve
public import Spec.github_com.soheilhy.cmux.cMux__closeDoneChans
public import Spec.github_com.soheilhy.cmux.cMux__handleErr
public import Proof.github_com.soheilhy.cmux.Connc
public import Perennial.Spec.sync.WaitGroup__Add
public import Perennial.Spec.sync.WaitGroup__Wait

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

theorem cmux.cMux.Serve.wp_proof
    (hserve : cmux.cMux.serve.spec (GF := GF) (hG := hG))
    (hClose : cmux.cMux.closeDoneChans.spec (GF := GF) (hG := hG))
    (hErr : cmux.cMux.handleErr.spec (GF := GF) (hG := hG))
    (hAdd : sync.WaitGroup.Add.spec (GF := GF) (hG := hG))
    (hWait : sync.WaitGroup.Wait.spec (GF := GF) (hG := hG)) :
    cmux.cMux.Serve.spec (GF := GF) (hG := hG) := by
  intro hTb m la P Q
  wp_start as ⟨Hm, Htok⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold cmux.muxServe at Hm
  icases Hm with ⟨%l, %γs, %donec, %es, #HM, Hcl, Hs, Hl⟩
  ihave #HM' := HM
  iunfold cmux.isMux at HM'
  icases HM' with ⟨%sls, %γm, #Hf, #Hsls, #Hes, -, -⟩
  ihave #Hf' := Hf
  iunfold cmux.muxFields at Hf'
  icases Hf' with ⟨%errh, %γd, #Hroot, -, -, -, #Hdp, -, -, -⟩
  ihave #Hclos : cmux.muxClosable m $$ []
  · unfold cmux.muxClosable
    iexists l, la, P, Q, γs, donec, es
    iexact HM
  wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  trace_state
  sorry

end proof

end EtcdGrove
end Perennial
