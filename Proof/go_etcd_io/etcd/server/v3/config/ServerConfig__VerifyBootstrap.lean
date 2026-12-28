/-
Proof of `config.ServerConfig.VerifyBootstrap.spec` (claim #34, stage 2, 2026-11-25): over
`hasLocalMember`, the pending `advertiseMatchesCluster` (names only, a hypothesis), `CheckDuplicateURL`,
`types.URLsMap.String` (also as `fmt`'s `%s` of the map, `fmt.stringMethodSpec`) and `ShouldDiscover`.
-/
module

public import Spec.fmt.ErrorfErr
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__VerifyBootstrap
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__hasLocalMember
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__advertiseMatchesCluster
public import Spec.go_etcd_io.etcd.server.v3.config.CheckDuplicateURL
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ShouldDiscover
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLsMap__String
public import Spec.fmt.Errorf

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.config.Assumptions]

/-- **`err != nil` on any error** (the checks' errors): `i == nil` on an interface steps to
`decide (i = nil)` for every `i` (a copy of `bootstrapSnapshot.lean`'s local rule, derived from
Perennial's `go_eq_interface`; no new trust). -/
local instance (priority := high) verifyBootstrap_eq_interface_nil_r (elems : List go.InterfaceElem)
    (i : GoInterface) :
    ⟦GoOp GoEquals (go.InterfaceType elems), (#i, #interface.nil)⟧ ⤳[under]
      #(decide (i = interface.nil)) := by
  have h := go.go_eq_interface (elems := elems) i interface.nil
  cases i <;> simpa using h

/-- `wp_proof` for any `Er` (`ErrAny`). -/
theorem config.ServerConfig.VerifyBootstrap.wp_proofErr (Er : GoInterface → IProp GF) [hA : ErrAny Er]
    (hLocal : config.ServerConfig.hasLocalMember.specErr Er (GF := GF) (hG := hG))
    (hAdv : config.ServerConfig.advertiseMatchesCluster.specErr Er (GF := GF) (hG := hG))
    (hDup : config.CheckDuplicateURL.spec (GF := GF) (hG := hG))
    (hStr : types.URLsMap.String.spec (GF := GF) (hG := hG))
    (hDisc : config.ServerConfig.ShouldDiscover.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.Errorf.specErr Er (GF := GF) (hG := hG)) :
    config.ServerConfig.VerifyBootstrap.specErr Er (GF := GF) (hG := hG) := by
  intro p cfg m urls peer Hsum Hplain Hbytes Hadv
  wp_start as ⟨#Hname, #Hmapf, #Hpeerf, #Hlgf, #Hdcf, #Hm, #Hurls, #Hpeer, #Hzlg⟩
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Htypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  -- `URLsMap.String` of the initial cluster, as `fmt` calls it (`%s`)
  have hE := go.method_set_is (t := go_etcd_io.etcd.client.pkg.v3.types.URLsMap.ty) go!"Error"
  have hF := go.method_set_is (t := go_etcd_io.etcd.client.pkg.v3.types.URLsMap.ty) go!"Format"
  have hS := go.method_set_is (t := go_etcd_io.etcd.client.pkg.v3.types.URLsMap.ty) go!"String"
  have hC := go.method_set_is (t := go_etcd_io.etcd.client.pkg.v3.types.URLsMap.ty) go!"CanInterface"
  simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at hE hF hS hC
  try wp_auto
  wp_apply hLocal p cfg m $$ [] as %err1 Herr1
  · iframe #
  try wp_auto
  wp_if_destruct
  rotate_left
  · -- `err != nil`: the error
    try wp_auto
    iapply HΦ
    icases Herr1 with (H | %H)
    · ileft; iexact H
    · exact absurd H.1 (by assumption)
  icases Herr1 with (H | %H)
  · ihave %Hne := hA.ne _ $$ H
    exact absurd rfl Hne
  have Hin := H.2
  try wp_auto
  wp_apply hAdv p cfg m urls peer Hin (Hadv Hin) $$ [] as %err2 Herr2
  · iframe #
  try wp_auto
  wp_if_destruct
  rotate_left
  · -- `err != nil`: the error
    try wp_auto
    iapply HΦ
    ileft; iapply errOrNil_ne Er _ (by assumption) $$ Herr2
  try wp_auto
  wp_apply hDup cfg.InitialPeerURLsMap' m urls Hplain $$ [] as %dup -
  · iframe #
  wp_if_destruct
  rotate_left
  · -- a repeated URL: an error naming the initial cluster
    try wp_auto
    wp_apply wp_slice_literal (V := GoInterface)
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_apply hErrorf _ _ _ _ (by fmt_no_w) $$ [Hasl] as %e ⟨-, He⟩
    · iframe #; iframe Hasl
      iapply (_root_.Perennial.fmt.argsOk_intro (ds := [⟨W8 115, false⟩]) (by rfl))
      unfold _root_.Perennial.fmt.argsOkAt _root_.Perennial.fmt.argsOkAt
      isplitl
      · unfold _root_.Perennial.fmt.argOkAt
        iright; iright; ileft
        isplitr
        · ipureintro; refine ⟨by decide, rfl, fun h => by cases h⟩
        unfold _root_.Perennial.fmt.argOk
        iright; iright
        isplitr
        · unfold _root_.Perennial.fmt.stringMethodSpec
          imodintro
          iintro %Φ' HΦ'
          wp_apply hStr cfg.InitialPeerURLsMap' m urls Hsum Hplain Hbytes $$ [] as %s' -
          · iframe #
          iapply HΦ'
        · ipureintro; exact ⟨hF, hE, hS, hC⟩
      · itrivial
    (try wp_auto)
    iapply HΦ
    ileft; iexact He
  try wp_auto
  -- `c.InitialPeerURLsMap.String()`
  try wp_auto
  wp_apply hStr cfg.InitialPeerURLsMap' m urls Hsum Hplain Hbytes $$ [] as %s -
  try (· iframe #)
  -- `c.InitialPeerURLsMap.String() == "" && !c.ShouldDiscover()`
  by_cases hs : s = ([] : GoString)
  · subst hs
    rw [show decide (([] : GoString) = []) = true from rfl]
    try wp_auto
    wp_apply hDisc p cfg $$ [] as %b -
    try (· iframe #)
    cases b
    · -- no discovery either: the error
      try wp_auto
      wp_apply hErrorf _ _ _ DFrac.discard (by fmt_no_w) $$ [] as %e ⟨-, He⟩
      · iframe #
        isplitl
        · iapply ownSlice_nil
        fmt_args_ok
      (try wp_auto)
      iapply HΦ
      ileft; iexact He
    · (try wp_auto); iapply HΦ; iright; ipureintro; exact ⟨rfl, Hin⟩
  · rw [show decide (s = ([] : GoString)) = false from decide_eq_false hs]
    (try wp_auto); iapply HΦ; iright; ipureintro; exact ⟨rfl, Hin⟩

theorem config.ServerConfig.VerifyBootstrap.wp_proof
    (hLocal : config.ServerConfig.hasLocalMember.spec (GF := GF) (hG := hG))
    (hAdv : config.ServerConfig.advertiseMatchesCluster.spec (GF := GF) (hG := hG))
    (hDup : config.CheckDuplicateURL.spec (GF := GF) (hG := hG))
    (hStr : types.URLsMap.String.spec (GF := GF) (hG := hG))
    (hDisc : config.ServerConfig.ShouldDiscover.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.Errorf.spec (GF := GF) (hG := hG)) :
    config.ServerConfig.VerifyBootstrap.spec (GF := GF) (hG := hG) :=
  fun p cfg m urls peer h1 h2 h3 h4 => by
    iintro %Φ Hpre HΦ
    wp_apply (config.ServerConfig.VerifyBootstrap.wp_proofErr errNe (config.ServerConfig.hasLocalMember.specErr_errNe hLocal)
      (config.ServerConfig.advertiseMatchesCluster.specErr_errNe hAdv) hDup hStr hDisc (fmt.Errorf.specErr_errNe hErrorf)
      p cfg m urls peer h1 h2 h3 h4) $$ Hpre as %err H
    iapply HΦ
    icases H with (%h | %h)
    · ipureintro; left; exact h
    · ipureintro; right; exact h

end proof

end EtcdGrove
end Perennial
