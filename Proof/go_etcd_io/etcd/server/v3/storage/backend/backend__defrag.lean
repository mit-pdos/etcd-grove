/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__defrag.lean` (#92 landing 2a, plain mode):
`b.defragMu.Lock()` (`isBackend`'s mutex, `defragMuOk`, its resource `defragRes`), `b.defragMu.Unlock()` deferred, and the call by
`b.nonBlockingDefrag` (`isBackend`'s `defragFldOk`) to `defragNonBlocking` or `defragBlocking`, through their specs.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__defrag
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__defragBlocking
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__defragNonBlocking

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs go_etcd_io.etcd.server.v3.storage.backend backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `b.defrag()`: see the file header. -/
theorem backend.backend.defrag.wp_proof
    (hB : backend.backend.defragBlocking.spec (GF := GF) (hG := hG))
    (hNB : backend.backend.defragNonBlocking.spec (GF := GF) (hG := hG)) :
    backend.backend.defrag.spec (GF := GF) (hG := hG) := by
  intro hT hR γ P W Pk Pkh Sv Pr Hk md b qo path J j h
  wp_start as ⟨#Hb, #Hcmt, #Htag, Hopen, Hwb, Hwb2, Hwb3, Hlt, Hrd, #Hok, Hpath, #Hbf, Hdir⟩
  -- (#92 landing 2a-bis, B4 (b)) `b.nonBlockingDefrag` is `isBackend`'s
  ihave #Hfl := isBackendS_defragFldOk γ P W Pk Pkh Sv b Pr Hk $$ Hb
  iunfold defragFldOk at Hfl
  icases Hfl with ⟨%nb, %bo, %o, %sy, #Hnb, -⟩
  -- (#92 landing 2a-bis, B1) `defragMu`'s mutex is `isBackend`'s
  ihave #Hdm := isBackendS_defragMuOk γ P W Pk Pkh Sv b Pr Hk $$ Hb
  iunfold defragMuOk at Hdm
  icases Hdm with ⟨%γm, #Hmx, -⟩
  try wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmx] as ⟨Hown, Hres⟩
  try wp_auto
  cases nb
  · try wp_auto
    wp_apply (hB γ P W Pk Pkh Sv Pr Hk md b qo path J j h) $$ [$Hb $Hcmt $Htag $Hopen $Hwb $Hwb2 $Hres $Hpath $Hbf $Hdir]
      as %err ⟨Hopen, Hres, Hpath, Hdir⟩
    try wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmx $Hown $Hres]
    try wp_auto
    iapply HΦ
    iframe
  · try wp_auto
    wp_apply (hNB γ P W Pk Pkh Sv Pr Hk md b qo path J j h) $$ [$Hb $Hcmt $Htag $Hopen $Hwb $Hwb2 $Hwb3 $Hlt $Hrd $Hok $Hres $Hpath $Hbf $Hdir]
      as %err ⟨Hopen, Hlt, Hrd, Hres, Hpath, Hdir⟩
    try wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmx $Hown $Hres]
    try wp_auto
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial
