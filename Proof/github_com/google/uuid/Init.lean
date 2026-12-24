/-
Package initialization of `github_com.google.uuid`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs their
translated initializers: the array literals `Max` and
`xvalues`, `jsonNull` (`[]byte("null")`), `timeNow = time.Now`, `rander = rand.Reader`, `ifname`, `poolEnabled`,
`poolPos`. The four name-space UUIDs (`NameSpaceDNS`, ...; `hash.go:15-18`) are goose `[[skip]]`s.
-/
module

public import Proof.github_com.google.uuid.Base
public import Perennial.Proof.bytes.Link
public import Perennial.Proof.crypto.rand.Link
public import Perennial.Proof.crypto.sha1.Link
public import Perennial.Proof.encoding.binary.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.hash.Link
public import Perennial.Proof.io.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.time.Link
public import Proof.encoding.hex.Init
public import Proof.encoding.json.Init
public import Proof.net.Init
public import Proof.os.Init
public import Proof.runtime.PkgInitExt

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial

/-- `x ∈ [a, ..., x, ...]`, linear in the list (`simp` overflows on the long ones). -/
local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.github_com.google.uuid.Assumptions]

namespace github_com.google.uuid

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem wp_initialize'_lb [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (hfips : _root_.Perennial.crypto.fips140.godebugFips140 = go!"" ∨ _root_.Perennial.crypto.fips140.godebugFips140 = go!"off")
    (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.google.uuid get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.google.uuid }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := _) lastV7time _ as HlastV7time
  wp_apply wp_GlobalAlloc (V := _) pool _ as Hpool
  wp_apply wp_GlobalAlloc (V := _) poolPos _ as HpoolPos
  wp_apply wp_GlobalAlloc (V := _) poolMu _ as HpoolMu
  wp_apply wp_GlobalAlloc (V := _) poolEnabled _ as HpoolEnabled
  wp_apply wp_GlobalAlloc (V := _) rander _ as Hrander
  wp_apply wp_GlobalAlloc (V := _) xvalues _ as Hxvalues
  wp_apply wp_GlobalAlloc (V := _) timeNow _ as HtimeNow
  wp_apply wp_GlobalAlloc (V := _) clockSeq _ as HclockSeq
  wp_apply wp_GlobalAlloc (V := _) lasttime _ as Hlasttime
  wp_apply wp_GlobalAlloc (V := _) timeMu _ as HtimeMu
  wp_apply wp_GlobalAlloc (V := _) jsonNull _ as HjsonNull
  wp_apply wp_GlobalAlloc (V := _) interfaces _ as Hinterfaces
  wp_apply wp_GlobalAlloc (V := _) zeroID _ as HzeroID
  wp_apply wp_GlobalAlloc (V := _) nodeID _ as HnodeID
  wp_apply wp_GlobalAlloc (V := _) ifname _ as Hifname
  wp_apply wp_GlobalAlloc (V := _) nodeMu _ as HnodeMu
  wp_apply wp_GlobalAlloc (V := _) Max _ as HMax
  wp_apply wp_GlobalAlloc (V := _) Nil _ as HNil
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.strings _root_.Perennial.strings.initialize'
      EtcdGrove.ExternalInit.strings _root_.Perennial.strings.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd15⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.errors _root_.Perennial.errors.initialize'
      EtcdGrove.ExternalInit.errors _root_.Perennial.errors.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd14⟩
  wp_apply (_root_.Perennial.encoding.hex.wp_initialize'_lb _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd13⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.crypto.rand _root_.Perennial.crypto.rand.initialize'
      EtcdGrove.ExternalInit.crypto_rand (_root_.Perennial.crypto.rand.wp_initialize' hfips) _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd12⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.io _root_.Perennial.io.initialize'
      EtcdGrove.ExternalInit.io _root_.Perennial.io.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd11⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.time _root_.Perennial.time.initialize'
      EtcdGrove.ExternalInit.time _root_.Perennial.time.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd10⟩
  wp_apply (_root_.Perennial.encoding.json.wp_initialize'_lb _ Hinit.2.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd9⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.bytes _root_.Perennial.bytes.initialize'
      EtcdGrove.ExternalInit.bytes _root_.Perennial.bytes.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd8⟩
  wp_apply (_root_.Perennial.net.wp_initialize'_lb _ Hinit.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd7⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.sync _root_.Perennial.sync.initialize'
      EtcdGrove.ExternalInit.sync _root_.Perennial.sync.wp_initialize' _ Hinit.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd6⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.hash _root_.Perennial.hash.initialize'
      EtcdGrove.ExternalInit.hash _root_.Perennial.hash.wp_initialize' _ Hinit.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd5⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.crypto.sha1 _root_.Perennial.crypto.sha1.initialize'
      EtcdGrove.ExternalInit.crypto_sha1 _root_.Perennial.crypto.sha1.wp_initialize' _ Hinit.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd4⟩
  wp_apply (_root_.Perennial.os.wp_initialize'_lb _ Hinit.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd3⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.fmt _root_.Perennial.fmt.initialize'
      EtcdGrove.ExternalInit.fmt _root_.Perennial.fmt.wp_initialize' _ Hinit.2.2.1) _ $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.encoding.binary _root_.Perennial.encoding.binary.initialize'
      EtcdGrove.ExternalInit.encoding_binary _root_.Perennial.encoding.binary.wp_initialize' _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  -- translated initializer of Max))
  -- translated initializer of jsonNull))
  wp_apply wp_string_to_bytes go!"null" as %sn -
  try wp_auto
  -- translated initializer of timeNow))
  -- translated initializer of xvalues))
  -- translated initializer of rander))
  ihave #HcrR := _root_.Perennial.crypto.rand.isInitialized_access $$ Hd12
  iunfold _root_.Perennial.crypto.rand.isInitialized at HcrR
  try wp_auto
  -- translated initializer of poolEnabled))
  -- translated initializer of poolPos))
  -- translated initializer of _root_.Perennial.crypto.rand.Reader))
  iframe Hown
  is_pkg_init_finish

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (hfips : _root_.Perennial.crypto.fips140.godebugFips140 = go!"" ∨ _root_.Perennial.crypto.fips140.godebugFips140 = go!"off")
    (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.google.uuid get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.google.uuid }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb hfips get_is_pkg_init Hinit)


end github_com.google.uuid

end init

end Perennial
