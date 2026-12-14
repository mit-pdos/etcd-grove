/-
Package initialization of `github_com.google.uuid`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact (`Base.lean`): `rander` holds the default reader (`crypto/rand.Reader`'s value) and
`poolEnabled` holds `false`, for good (only the untranslated `SetRand`, `EnableRandPool` and
`DisableRandPool` write them). Its initializer allocates its variables, initializes its imports
(`encoding/binary`, `sync`, `time`, `io`, `crypto/rand`) and runs its variables' translated
initializers (`timeNow = time.Now`, `xvalues`' array literal, `rander = rand.Reader`, `poolEnabled =
false`, `poolPos = randPoolSize`). It takes the condition on `GODEBUG`'s `fips140` setting
(`hfips`) that `crypto/rand`'s initializer takes (Perennial's `crypto.rand.initialize'.spec`: it runs
`crypto/internal/fips140`'s). (google/uuid v1.3.1 since 2026-12-02; until then its model, models/uuid,
whose one variable was `xvalues`; until dsv-retire-2, 2026-11-25, names only, its `wp_initialize'` a
trust-boundary axiom.)
-/
module

public import SwiftPaxos.Proof.github_com.google.uuid.Base
public import Perennial.Proof.crypto.rand.Link
public import Perennial.Proof.encoding.binary.Link
public import Perennial.Proof.io.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.time.Link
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
  iapply wp_fupd
  wp_apply wp_GlobalAlloc (V := GoArray w8 256) pool _ as Hpool
  wp_apply wp_GlobalAlloc (V := w64) poolPos _ as HpoolPos
  wp_apply wp_GlobalAlloc (V := _root_.Perennial.sync.Mutex) poolMu _ as HpoolMu
  wp_apply wp_GlobalAlloc (V := Bool) poolEnabled _ as HpoolEnabled
  wp_apply wp_GlobalAlloc (V := GoInterface) rander _ as Hrander
  wp_apply wp_GlobalAlloc (V := GoArray w8 256) xvalues _ as Hxvalues
  wp_apply wp_GlobalAlloc (V := GoFunc) timeNow _ as HtimeNow
  wp_apply wp_GlobalAlloc (V := w16) clockSeq _ as HclockSeq
  wp_apply wp_GlobalAlloc (V := w64) lasttime _ as Hlasttime
  wp_apply wp_GlobalAlloc (V := _root_.Perennial.sync.Mutex) timeMu _ as HtimeMu
  wp_apply wp_GlobalAlloc (V := GoArray w8 6) zeroID _ as HzeroID
  wp_apply wp_GlobalAlloc (V := GoArray w8 6) nodeID _ as HnodeID
  wp_apply wp_GlobalAlloc (V := GoString) ifname _ as Hifname
  wp_apply wp_GlobalAlloc (V := _root_.Perennial.sync.Mutex) nodeMu _ as HnodeMu
  wp_apply wp_GlobalAlloc (V := github_com.google.uuid.UUID) Nil _ as HNil
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.crypto.rand _root_.Perennial.crypto.rand.initialize'
      EtcdGrove.ExternalInit.crypto_rand (_root_.Perennial.crypto.rand.wp_initialize' hfips) _ Hinit.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd5⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.io _root_.Perennial.io.initialize'
      EtcdGrove.ExternalInit.io _root_.Perennial.io.wp_initialize' _ Hinit.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd4⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.time _root_.Perennial.time.initialize'
      EtcdGrove.ExternalInit.time _root_.Perennial.time.wp_initialize' _ Hinit.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd3⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.sync _root_.Perennial.sync.initialize'
      EtcdGrove.ExternalInit.sync _root_.Perennial.sync.wp_initialize' _ Hinit.2.2.1) _ $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.encoding.binary _root_.Perennial.encoding.binary.initialize'
      EtcdGrove.ExternalInit.encoding_binary _root_.Perennial.encoding.binary.wp_initialize' _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  -- translated initializer of timeNow))
  ihave #HcrR := _root_.Perennial.crypto.rand.isInitialized_access $$ Hd5
  iunfold _root_.Perennial.crypto.rand.isInitialized at HcrR
  -- translated initializer of xvalues))
  try wp_auto
  -- translated initializer of rander))
  -- translated initializer of poolEnabled))
  -- translated initializer of poolPos))
  -- translated initializer of _root_.Perennial.crypto.rand.Reader))
  ipersist Hrander
  ipersist HpoolEnabled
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
