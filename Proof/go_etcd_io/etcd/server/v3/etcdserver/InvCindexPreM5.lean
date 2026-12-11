/-
(M5 bootfix, 2026-12-10, coordinator-E #84 7599535008, item 1) **The pre-m5 forms of `metaReadTx` and
`isMetaBackend`**, kept under new names (`metaReadTx0`, `isMetaBackend0`; their text at the merge base
`161d9edcf8`, before a7ebe8f16e/6220b3d6cd), with the one direction that holds: the current forms at the default
read view `ViewR := fun _ => True` imply them (`metaReadTx_preM5`, `isMetaBackend_preM5`).

The converse fails: the current `RLock` post also gives `□ metaRangeSpecR rt ViewR Tok`, the read of the raft-term
key `consistentIndexRaftTerm`, about which the pre-m5 text says nothing (its `metaReader` covers the keys
`consistent_index` and `term`, its `svRangeSpec` the key `storageVersion`). A reader whose `UnsafeRange` panics on
that key, or returns two values for it, meets `metaReadTx0` but not `metaReadTx … (fun _ => True)`. So bootfix-m5's
change is not "text unchanged": it moves the rows of the four `bootstrap.wp_proof*` axioms, which reach
`isMetaBackend` through `applyMetaAt` (`notes/specs-only/ledger.md`, its correction line).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindex

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.etcd.server.v3.storage

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `metaReadTx` as it was before bootfix-m5 (text of `161d9edcf8`): no raft-term read. -/
def metaReadTx0 (rt : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF) (RT : IProp GF) :
    IProp GF :=
  iprop(□ ({{ RT }} (App (Val #(methods rt.ty go!"RLock" rt.v)) (Val #()))
    {{ RET #(); ∃ Tok : IProp GF, Tok ∗ metaReader rt E View (fun _ => iprop(True)) Tok ∗
        □ svRangeSpec rt Tok ∗
        □ ({{ Tok }} (App (Val #(methods rt.ty go!"RUnlock" rt.v)) (Val #())) {{ RET #(); RT }}) }}))

instance metaReadTx0_persistent (rt : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF)
    (RT : IProp GF) : Persistent (metaReadTx0 rt E View RT) := by
  unfold metaReadTx0; infer_instance

/-- `isMetaBackend` as it was before bootfix-m5 (text of `161d9edcf8`), over `metaReadTx0`. -/
def isMetaBackend0 (b : GoInterface) (E : CoPset) (View : MetaCI → IProp GF) (RT BL : IProp GF) :
    IProp GF :=
  iprop(∃ bi : GoInterfaceOk, ⌜b = GoInterface.ok bi⌝ ∗
    □ ({{ True }} (App (Val #(methods bi.ty go!"ReadTx" bi.v)) (Val #()))
       {{ (rt : GoInterfaceOk), RET #(GoInterface.ok rt);
          metaReadTx0 rt E View RT ∗ metaReader rt E View (fun _ => iprop(True)) BL }}))

instance isMetaBackend0_persistent (b : GoInterface) (E : CoPset) (View : MetaCI → IProp GF)
    (RT BL : IProp GF) : Persistent (isMetaBackend0 b E View RT BL) := by
  unfold isMetaBackend0; infer_instance

/-- The current `metaReadTx` at the default read view implies the pre-m5 one (drop the raft-term read). Only this
direction holds (see the module's docstring). -/
theorem metaReadTx_preM5 (rt : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF) (RT : IProp GF) :
    metaReadTx rt E View RT (fun _ => iprop(True)) ⊢ metaReadTx0 rt E View RT := by
  iintro #Htx
  unfold metaReadTx metaReadTx0
  iintro !> %Φ !> HRT HΦ
  wp_apply Htx $$ [$HRT] as ⟨%Tok, HTok, #Hrd, #Hsv, #HrR, #HRU⟩
  iapply HΦ
  iexists Tok
  iframe HTok Hrd Hsv HRU

/-- The current `isMetaBackend` at the default read view implies the pre-m5 one. Only this direction holds. -/
theorem isMetaBackend_preM5 (b : GoInterface) (E : CoPset) (View : MetaCI → IProp GF) (RT BL : IProp GF) :
    isMetaBackend b E View RT BL (fun _ => iprop(True)) ⊢ isMetaBackend0 b E View RT BL := by
  iintro Hm
  unfold isMetaBackend isMetaBackend0
  icases Hm with ⟨%bi, %Hb, #HR⟩
  iexists bi
  isplitr
  · ipureintro; exact Hb
  iintro !> %Φ !> - HΦ
  wp_apply HR as %rt ⟨#Htx, #Hrd⟩
  iapply HΦ
  iframe Hrd
  iapply metaReadTx_preM5 $$ Htx

end defs

end EtcdGrove
end Perennial
