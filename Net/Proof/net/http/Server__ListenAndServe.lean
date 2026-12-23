/-
The proof of `Server.ListenAndServe` (`Net/Spec/net/http/Server__ListenAndServe.lean`) over its
body: `shuttingDown()` false (`Server.shuttingDown.wp_proof`, the server's `inShutdown`), the address read from
`Addr` (not `""`: `listenOk`), `net.Listen("tcp", la)` (`net.Listen.spec`); its error returned, or
the new listener shared (`lisInv_alloc`) and served by `s.Serve` (`Server.Serve.spec`).
-/
module

public import Net.Spec.net.http.Server__ListenAndServe
public import Net.Spec.net.http.Server__Serve
public import Net.Spec.net.Listen
public import Net.Proof.net.http.ServeLemmas
public import Net.Proof.net.Errors

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace net.http

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem' : net.http.Assumptions]
variable [π : NetProtoGS] [net.Assumptions]

attribute [local instance] GooseGlobalGS.gooseInvGS

theorem Server.ListenAndServe.wp_proof
    (wp_Listen : net.Listen.spec (GF := GF) (hG := hG))
    (wp_Serve : Server.Serve.spec (GF := GF) (hG := hG)) :
    Server.ListenAndServe.spec (GF := GF) (hG := hG) := by
  intro s la P Q path hpath hlen
  wp_start as ⟨#Henv, #Hre, #Hse, #Hctxi, #Hlogi, #Hneti, #Hsc, #Hsd, #Hss, Hrest, #Hkeys, #Hwp,
    #Hrp, #Htm, #Haddr, %Hok, Hau, #Haddrs⟩
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iunfold srvConst at Hsc
    icases Hsc with ⟨-, -, #H, -, -⟩
    iexact H
  try wp_auto
  wp_apply Server.shuttingDown.wp_proof $$ [$Hss $Hat]
  try wp_auto
  have hne : la ≠ go!"" := by
    rintro rfl
    exact absurd Hok (by decide)
  simp only [hne]
  try wp_auto
  wp_apply wp_Listen go!"tcp" net.tcpNet_tcp la $$ [Hau] as %lv %lerr Hl
  · iframe Hau
    ipureintro; exact Hok
  icases Hl with (⟨%He, %l, #Hli, Hnl, #Hon⟩ | ⟨%x, -, #Hre'⟩)
  rotate_left
  · ihave %Hne := net.resErr_netErr $$ Hre'
    have hne' := net.netErr_ne_nil (Hne.2 (by simp))
    rcases lerr with ei | _
    · try wp_auto
      iapply HΦ; itrivial
    · exact absurd rfl hne'
  subst He
  try wp_auto
  iapply fupd_wp
  imod (lisInv_alloc ⊤ _ l la true) $$ Hnl with #Hlinv
  imodintro
  wp_apply wp_Serve s lv l la P Q path hpath hlen
    $$ [$Henv $Hre $Hse $Hctxi $Hlogi $Hsc $Hsd $Hss $Hrest $Hkeys $Hwp $Hrp $Htm $Haddrs $Hli
      $Hon $Hlinv] as %err -
  try wp_auto
  iapply HΦ; itrivial

end proof

end net.http
end Perennial
