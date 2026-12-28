/- Lean-first (no Rocq counterpart).

**What the deployment server's initializer leaves besides its package fact, when it runs first** (metricsRights, 2026-12-25): prometheus's package
fact at the run's registry name (`PromRegGS.γ`), where the names of the metrics still to register are.

`wp_initialize'` returns the package's fact, which has prometheus's only at some registry name (`isPkgInitSome`): it also holds when nothing ran. At the
start of a program nothing is initialized, so both `dist.server` and `etcdstart` directly run `v3rpc`'s initializer, which imports prometheus.
The server now runs it before `etcdstart`. Each step is the package's initializer at a table that says that the packages still ahead are not
initialized (Perennial's `pkgInitOff`); `v3rpc`'s is `wp_initialize'_ran` (generated).

The proofs repeat those of `wp_initialize'_res` (`InitLinked.lean` of the two packages, generated): a new import of either package needs its line here.

* `etcdstart.wp_initialize'_first`, `dist.server.wp_initialize'_first`.

Linking tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.InitLinked
public import Proof.runtime.PkgInitRan

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [promreg_gs : EtcdGrove.prometheus.PromRegGS GF]
variable [_root_.Perennial.errors.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

namespace github_com.mit_pdos.etcd_grove.examples.lib.etcdstart

variable [package_sem : _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]

/-- **The first run of `etcdstart`'s initializer**: at a table that says that neither it nor `v3rpc` is initialized, prometheus's fact comes back at
the run's registry name. The five imports that run before `v3rpc` do not import it, so it is still not initialized when its turn comes, and it imports
prometheus itself. -/
theorem wp_initialize'_first [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (hfips : _root_.Perennial.crypto.fips140.godebugFips140 = go!"" ∨ _root_.Perennial.crypto.fips140.godebugFips140 = go!"off")
    (hbinlog : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (g : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart g) :
    {{ EtcdGrove.ownInitResL (pkgInitOff [pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart, pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] g) (EtcdGrove.regResL (GF := GF) regQs) }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitResL g (EtcdGrove.regResL (GF := GF) regQs) ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_resL_first (S := [pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc]) (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply (EtcdGrove.initResL_carry (pkgInitOff [pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] g) _ _ _ (_root_.Perennial.go_etcd_io.etcd.api.v3.mvccpb.wp_initialize'_lb _ (by solve_pkg_init_off Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
    $$ Hown as ⟨Hown, #Hd17⟩
  wp_apply (EtcdGrove.initResL_carry (pkgInitOff [pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] g) _ _ _ (EtcdGrove.initLb_of_spec pkg_id.github_com.goose_lang.primitive _root_.Perennial.github_com.goose_lang.primitive.initialize'
      EtcdGrove.ExternalInit.github_com_goose_lang_primitive _root_.Perennial.github_com.goose_lang.primitive.wp_initialize' _ (by solve_pkg_init_off Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
    $$ Hown as ⟨Hown, #Hd16⟩
  wp_apply (EtcdGrove.initResL_carry (pkgInitOff [pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] g) _ _ _ (EtcdGrove.initLb_of_spec pkg_id.sync _root_.Perennial.sync.initialize'
      EtcdGrove.ExternalInit.sync _root_.Perennial.sync.wp_initialize' _ (by solve_pkg_init_off Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
    $$ Hown as ⟨Hown, #Hd15⟩
  wp_apply (EtcdGrove.initResL_carry (pkgInitOff [pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] g) _ _ _ (EtcdGrove.initLb_of_spec pkg_id.context _root_.Perennial.context.initialize'
      EtcdGrove.ExternalInit.context _root_.Perennial.context.wp_initialize' _ (by solve_pkg_init_off Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
    $$ Hown as ⟨Hown, #Hd14⟩
  wp_apply (EtcdGrove.initResL_carry (pkgInitOff [pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] g) _ _ _ (EtcdGrove.initLb_of_spec pkg_id.strconv _root_.Perennial.strconv.initialize'
      EtcdGrove.ExternalInit.strconv _root_.Perennial.strconv.wp_initialize' _ (by solve_pkg_init_off Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
    $$ Hown as ⟨Hown, #Hd13⟩
  wp_apply (EtcdGrove.initResL_sub_off (pkgInitOff [pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] g) g (EtcdGrove.regResL (GF := GF) regQs)
      (EtcdGrove.regResL (GF := GF) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.regQs)
      (List.Sublist.map _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.slnil))))))))))))))))
      _ _ (EtcdGrove.initResL_of_ran_first g _ _ _ _ _ [pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] (List.mem_singleton.2 rfl)
        (_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.wp_initialize'_ran hfips hbinlog g Hinit.2.2.2.2.2.2.2.2.2.2.2.2.1)))
    $$ Hown as ⟨Hown, #Hd12, #Hprom⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (_root_.Perennial.go_etcd_io.etcd.client.v3.wp_initialize'_lb hbinlog _ Hinit.2.2.2.2.2.2.2.2.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd11⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (_root_.Perennial.google_golang_org.grpc.keepalive.wp_initialize'_lb _ Hinit.2.2.2.2.2.2.2.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd10⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (_root_.Perennial.google_golang_org.grpc.wp_initialize'_lb hbinlog _ Hinit.2.2.2.2.2.2.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd9⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (EtcdGrove.initLb_of_spec pkg_id.time _root_.Perennial.time.initialize'
      EtcdGrove.ExternalInit.time _root_.Perennial.time.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd8⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (_root_.Perennial.go_etcd_io.etcd.server.v3.features.wp_initialize'_lb _ Hinit.2.2.2.2.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd7⟩
  wp_apply (EtcdGrove.initResL_sub _ (EtcdGrove.regResL (GF := GF) regQs)
      (EtcdGrove.regResL (GF := GF) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.regQs)
      (List.Sublist.map _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.slnil))))))))))))))))
      _ _ (_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.wp_initialize'_res hfips hbinlog _ Hinit.2.2.2.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd6⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (_root_.Perennial.go_etcd_io.etcd.server.v3.config.wp_initialize'_lb hbinlog _ Hinit.2.2.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd5⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (_root_.Perennial.go_etcd_io.etcd.client.pkg.v3.types.wp_initialize'_lb _ Hinit.2.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd4⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (_root_.Perennial.go_uber_org.zap.wp_initialize'_lb _ Hinit.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd3⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (_root_.Perennial.net.http.wp_initialize'_lb _ Hinit.2.2.1))
    $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (_root_.Perennial.net.wp_initialize'_lb _ Hinit.2.1))
    $$ Hown as ⟨Hown, #Hd1⟩
  iframe Hown Hprom
  is_pkg_init_finish

end github_com.mit_pdos.etcd_grove.examples.lib.etcdstart

namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.server

variable [package_sem : _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]

/-- **The first run of the deployment server's initializer**: at a table that says that it, `etcdstart` and `v3rpc` are not initialized (any table, at
the program's start: `EtcdGrove.ownInitResL_of_empty`), prometheus's fact comes back at the run's registry name. Its direct import of `v3rpc` runs before `etcdstart`. -/
theorem wp_initialize'_first [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (hfips : _root_.Perennial.crypto.fips140.godebugFips140 = go!"" ∨ _root_.Perennial.crypto.fips140.godebugFips140 = go!"off")
    (hbinlog : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (hhost : EtcdGrove.netutil.GetDefaultHost.spec (GF := GF) (hG := hG))
    (g : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server g) :
    {{ EtcdGrove.ownInitResL (pkgInitOff [pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server, pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart, pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] g) (EtcdGrove.regResL (GF := GF) regQs) }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitResL g (EtcdGrove.regResL (GF := GF) regQs) ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_resL_first (S := [pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart, pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc]) (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply (EtcdGrove.initResL_sub (pkgInitOff [pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart, pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] g) (EtcdGrove.regResL (GF := GF) regQs)
      (EtcdGrove.regResL (GF := GF) _root_.Perennial.go_etcd_io.etcd.server.v3.storage.wal.regQs)
      (List.Sublist.map _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons₂ _ (List.Sublist.slnil))))))))))))))))))
      _ _ (_root_.Perennial.go_etcd_io.etcd.server.v3.storage.wal.wp_initialize'_res hfips _ (by solve_pkg_init_off Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
    $$ Hown as ⟨Hown, #Hd23⟩
  wp_apply (EtcdGrove.initResL_carry (pkgInitOff [pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart, pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] g) _ _ _ (_root_.Perennial.go_etcd_io.etcd.server.v3.features.wp_initialize'_lb _ (by solve_pkg_init_off Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
    $$ Hown as ⟨Hown, #Hd22⟩
  wp_apply (EtcdGrove.initResL_carry (pkgInitOff [pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart, pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] g) _ _ _ (_root_.Perennial.go_etcd_io.etcd.server.v3.config.wp_initialize'_lb hbinlog _ (by solve_pkg_init_off Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
    $$ Hown as ⟨Hown, #Hd21⟩
  wp_apply (EtcdGrove.initResL_carry (pkgInitOff [pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart, pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] g) _ _ _ (_root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.wp_initialize'_lb _ (by solve_pkg_init_off Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
    $$ Hown as ⟨Hown, #Hd20⟩
  wp_apply (EtcdGrove.initResL_carry (pkgInitOff [pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart, pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] g) _ _ _ (_root_.Perennial.go_etcd_io.etcd.client.pkg.v3.types.wp_initialize'_lb _ (by solve_pkg_init_off Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
    $$ Hown as ⟨Hown, #Hd19⟩
  wp_apply (EtcdGrove.initResL_carry (pkgInitOff [pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart, pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] g) _ _ _ (EtcdGrove.initLb_of_spec pkg_id.github_com.goose_lang.primitive _root_.Perennial.github_com.goose_lang.primitive.initialize'
      EtcdGrove.ExternalInit.github_com_goose_lang_primitive _root_.Perennial.github_com.goose_lang.primitive.wp_initialize' _ (by solve_pkg_init_off Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
    $$ Hown as ⟨Hown, #Hd18⟩
  wp_apply (EtcdGrove.initResL_carry (pkgInitOff [pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart, pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] g) _ _ _ (_root_.Perennial.google_golang_org.grpc.keepalive.wp_initialize'_lb _ (by solve_pkg_init_off Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
    $$ Hown as ⟨Hown, #Hd17⟩
  wp_apply (EtcdGrove.initResL_carry (pkgInitOff [pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart, pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] g) _ _ _ (_root_.Perennial.google_golang_org.grpc.wp_initialize'_lb hbinlog _ (by solve_pkg_init_off Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
    $$ Hown as ⟨Hown, #Hd16⟩
  wp_apply (EtcdGrove.initResL_carry (pkgInitOff [pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart, pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] g) _ _ _ (_root_.Perennial.go_uber_org.zap.wp_initialize'_lb _ (by solve_pkg_init_off Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
    $$ Hown as ⟨Hown, #Hd15⟩
  wp_apply (EtcdGrove.initResL_sub_off (pkgInitOff [pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart, pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] g) g (EtcdGrove.regResL (GF := GF) regQs)
      (EtcdGrove.regResL (GF := GF) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.regQs)
      (List.Sublist.map _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.slnil))))))))))))))))))
      _ _ (EtcdGrove.initResL_of_ran_first g _ _ _ _ _ [pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart, pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] (List.Mem.tail _ (List.Mem.head _))
        (_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.wp_initialize'_ran hfips hbinlog g Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
    $$ Hown as ⟨Hown, #Hd14, #Hprom⟩
  wp_apply (EtcdGrove.initResL_sub _ (EtcdGrove.regResL (GF := GF) regQs)
      (EtcdGrove.regResL (GF := GF) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.regQs)
      (List.Sublist.map _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.slnil))))))))))))))))))
      _ _ (_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.wp_initialize'_res hfips hbinlog _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd13⟩
  wp_apply (EtcdGrove.initResL_sub _ (EtcdGrove.regResL (GF := GF) regQs)
      (EtcdGrove.regResL (GF := GF) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.regQs)
      (List.Sublist.map _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.slnil))))))))))))))))))
      _ _ (_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.wp_initialize'_res hfips hbinlog _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd12⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (_root_.Perennial.net.http.wp_initialize'_lb _ Hinit.2.2.2.2.2.2.2.2.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd11⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (_root_.Perennial.net.wp_initialize'_lb _ Hinit.2.2.2.2.2.2.2.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd10⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (EtcdGrove.initLb_of_spec pkg_id.errors _root_.Perennial.errors.initialize'
      EtcdGrove.ExternalInit.errors _root_.Perennial.errors.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd9⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (EtcdGrove.initLb_of_spec pkg_id.context _root_.Perennial.context.initialize'
      EtcdGrove.ExternalInit.context _root_.Perennial.context.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd8⟩
  wp_apply (EtcdGrove.initResL_sub _ (EtcdGrove.regResL (GF := GF) regQs)
      (EtcdGrove.regResL (GF := GF) _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.regQs)
      (List.Sublist.map _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.slnil))))))))))))))))))
      _ _ (_root_.Perennial.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.wp_initialize'_res hfips hbinlog _ Hinit.2.2.2.2.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd7⟩
  wp_apply (EtcdGrove.initResL_sub _ (EtcdGrove.regResL (GF := GF) regQs)
      (EtcdGrove.regResL (GF := GF) _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.regQs)
      (List.Sublist.map _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.slnil))))))))))))))))))
      _ _ (_root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.wp_initialize'_res hfips _ Hinit.2.2.2.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd6⟩
  wp_apply (EtcdGrove.initResL_sub _ (EtcdGrove.regResL (GF := GF) regQs)
      (EtcdGrove.regResL (GF := GF) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.regQs)
      (List.Sublist.map _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.slnil))))))))))))))))))
      _ _ (_root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.wp_initialize'_res hfips hbinlog hhost _ Hinit.2.2.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd5⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (EtcdGrove.initLb_of_spec pkg_id.time _root_.Perennial.time.initialize'
      EtcdGrove.ExternalInit.time _root_.Perennial.time.wp_initialize' _ Hinit.2.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd4⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (EtcdGrove.initLb_of_spec pkg_id.strings _root_.Perennial.strings.initialize'
      EtcdGrove.ExternalInit.strings _root_.Perennial.strings.wp_initialize' _ Hinit.2.2.2.1))
    $$ Hown as ⟨Hown, #Hd3⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (EtcdGrove.initLb_of_spec pkg_id.strconv _root_.Perennial.strconv.initialize'
      EtcdGrove.ExternalInit.strconv _root_.Perennial.strconv.wp_initialize' _ Hinit.2.2.1))
    $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (_root_.Perennial.os.wp_initialize'_lb _ Hinit.2.1))
    $$ Hown as ⟨Hown, #Hd1⟩
  iframe Hown Hprom
  is_pkg_init_finish

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.server

end init

end Perennial
