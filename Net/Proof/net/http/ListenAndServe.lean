/-
`http.ListenAndServe(a, nil)`'s spec serving net/rpc (`Net/Spec/net/http/ListenAndServe.lean`,
`ListenAndServe.spec_rpc`) over its body: the new server `&Server{Addr: a, Handler: nil}` split into
its fields (its mutex made, over `srvMuInv`'s two `nil` maps), the read-only ones kept (`srvConst`,
`srvDflt`, `srvServe`, `srvServeRest`, as `Serve.wp_proofHandler` does for `http.Serve`'s server),
the server's handler at `a` from `DefaultServeMux`'s route to the rpc handler
(`srvAddrH_nil_rpcAddr`, `srvHandler_intro`: the listener at the valid `a` takes `a` alone,
`lisAccepts_addrOk`), the right to listen at `a` from its protocols (`listen_au`), then
`Server.ListenAndServe`. The thread token is the caller's, kept. Lean-first.
-/
module

public import Net.Spec.net.http.ListenAndServe
public import Net.Spec.net.http.Server__ListenAndServe
public import Net.Proof.net.http.ServeRpc
public import Net.Proof.net.http.ServeLoopLemmas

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
variable [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

theorem ListenAndServe.wp_proof_rpc
    (wp_LAS : Server.ListenAndServe.spec (GF := GF) (hG := hG))
    (wp_PathUnescape : net.url.PathUnescape.spec (GF := GF) (hG := hG))
    (wp_IndexByte : strings.IndexByte.spec (GF := GF) (hG := hG))
    (wp_Count : strings.Count.spec (GF := GF) (hG := hG))
    (wp_EscapedPath : net.url.URL.EscapedPath.spec (GF := GF) (hG := hG)) :
    ListenAndServe.spec_rpc (GF := GF) (hG := hG) := by
  intro W A a path hp hlen
  wp_start as Hpre
  icases Hpre with ⟨#Henv, %Ha, #Hap, #Hmux, Htok⟩
  ihave #Hctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hlog : isPkgInit (PROP := IProp GF) pkg_id.log $$ []
  · iPkgInit
  ihave #Hnet : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Hatomic : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  ihave #Hurl : isPkgInit (PROP := IProp GF) pkg_id.net.url $$ []
  · iPkgInit
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  iunfold httpSrvEnv at Henv
  icases Henv with ⟨#He, #Hre, #Hse, #Hk, #Htm, #Hwp, #Hrp⟩
  try wp_auto
  icases typedPointsto_split _ _ _ $$ «$r0» with S
  simp only [TypedPointsto.typedPointstoDef, named]
  icases S with ⟨Hadr, Hh, Hdg, Htls, Hrt, Hrht, Hwt, -, Hmhb, Hmhvc, Htnp, Hcs, Hel, Hbc, Hcc, -,
    Hpr, -, Hsd, -, Hnpo, Hnpe, Hmu, Hls, Hac, -, -, -, -, -, Hlg, -⟩
  ipersist Hadr
  ipersist Hh
  ipersist Hdg
  ipersist Htls
  ipersist Hrt
  ipersist Hrht
  ipersist Hwt
  ipersist Hmhb
  ipersist Hmhvc
  ipersist Htnp
  ipersist Hcs
  ipersist Hel
  ipersist Hbc
  ipersist Hcc
  ipersist Hpr
  ipersist Hsd
  imod sync.init_Mutex (srvMuInv (GF := GF) «$r0_ptr») ⊤
    (structFieldRef net.http.Server go!"mu" «$r0_ptr») $$ Hmu [Hls Hac] with #Hmx
  · inext
    iunfold srvMuInv
    iunfold mapField
    isplitl [Hac]
    · iexists _; iframe Hac; ileft; ipureintro; rfl
    · iexists _; iframe Hls; ileft; ipureintro; rfl
  ihave #Hsc : srvConst (GF := GF) «$r0_ptr» $$ []
  · iunfold srvConst; iframe #
  ihave #Hsdf : srvDflt (GF := GF) «$r0_ptr» $$ []
  · iunfold srvDflt
    simp only [show (W64 0 : w64) = 0 from rfl]
    iframe #
  ihave #Hss : srvServe (GF := GF) «$r0_ptr» $$ []
  · iunfold srvServe
    simp only [show (W64 0 : w64) = 0 from rfl, map.nil]
    iframe #
    rw [sync.atomic.ownBool_unseal]; unfold sync.atomic.ownBoolDef
    have hz : (_root_.Perennial.zero_val sync.atomic.Bool') =
        { «_#0'» := _root_.Perennial.zero_val _, v' := sync.atomic.b32w false : sync.atomic.Bool' } :=
      rfl
    rw [← hz]
    iexact Hsd
  ihave #Hsa : □ (∀ b, ⌜addrOk b = true ∧ lisAccepts a b⌝ →
      srvAddr (GF := GF) «$r0_ptr» b (net.rpc.reqProto (Gg := hG.goose_globalGS) W b)
        (net.rpc.respProto (Gg := hG.goose_globalGS) W b) path) $$ []
  · imodintro
    iintro %b %hb
    have hab : a = b := (lisAccepts_addrOk Ha.1).1 hb.2
    subst hab
    ihave Hb := srvAddrH_nil_rpcAddr wp_PathUnescape wp_IndexByte wp_Count wp_EscapedPath W A path a
      hp Ha.2 $$ [Hsync Hurl Hstr Hap Hmux]
    · iframe Hsync Hurl Hstr Hap Hmux
    iunfold srvAddrH at Hb
    icases Hb with ⟨%hQ, #Hp, #Hz, #Hbr, #Hhc⟩
    iunfold srvAddr
    iframe Hp Hz Hbr
    isplitr
    · ipureintro; exact hQ
    imodintro
    iintro %cn
    iapply srvHandler_intro «$r0_ptr» _ cn a _ _ path hp
    iframe Hse Hh Hdg
    iapply Hhc
  ihave #Hproto : addrProto (Gg := hG.goose_globalGS) a (net.rpc.reqProto (Gg := hG.goose_globalGS) W a)
      (net.rpc.respProto (Gg := hG.goose_globalGS) W a) $$ []
  · iunfold net.rpc.rpcAddrP at Hap
    icases Hap with ⟨#H, -, -⟩
    iexact H
  wp_apply wp_LAS «$r0_ptr» a (net.rpc.reqProto (Gg := hG.goose_globalGS) W)
      (net.rpc.respProto (Gg := hG.goose_globalGS) W) path hp hlen
    $$ [$He $Hre $Hse $Hctx $Hlog $Hnet $Hsc $Hsdf $Hss $Hk $Hwp $Hrp $Htm $Hadr $Hsa
      Hnpo Hnpe Hlg] as %err -
  · isplitl [Hnpo Hnpe Hlg]
    · iunfold srvServeRest
      isplitr; · iexact Htls
      isplitr; · iexact Hbc
      isplitr; · iexact Hcc
      isplitr; · iexact Hel
      isplitl [Hnpo]; · iexact Hnpo
      isplitl [Hnpe]; · iexact Hnpe
      iexact Hlg
    isplitr
    · ipureintro; simp [listenOk, Ha.1]
    imod listen_au a _ _ $$ Hproto with ⟨Ht, Hk⟩
    imodintro
    isplitl [Ht]
    · iapply (lisToks_addrOk _ Ha.1).2 $$ Ht
    · iintro Ht
      iapply Hk
      iapply (lisToks_addrOk _ Ha.1).1 $$ Ht
  try wp_auto
  iapply HΦ; iexact Htok

end proof

end net.http
end Perennial
