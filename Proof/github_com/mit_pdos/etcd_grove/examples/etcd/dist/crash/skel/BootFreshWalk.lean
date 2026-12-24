/- Lean-first (no Rocq counterpart).

**The fresh path's state-moving calls at the member's level** (skeleton K2-boot, etcd-grove-d4 hSC, 2026-12-11): each
store spec of `skel/Specs/BootOps.lean` composed with its client update from the member invariant
(`skel/MemberU.lean`), giving the triple the boot thread uses in `bootstrap`'s fresh branches (`bootstrap.go:75-140`,
fork `ffcd2bf6`) over the boot thread's share `bootPreU` (I-F):

* `removeBackendDurably` (`:93`): `bootPreU d0 → bootPreU d0.removed`;
* `wal.Discard` (`:96`) (with its two error arms, exits of the walk, batch 3): `bootPreU d0` kept, `d0` with no backend (the code's pin, developer fact "`Discard` runs only after
  `removeBackendDurably` succeeded", `:91-96`), the WAL at `none`;
* `bootstrapBackend(cfg, false)` (`:103`): `bootPreU d0 → bootPreU (openStep d0)`;
* `wal.Create` (`bootstrapStorage` → `bootstrapNewWAL`): `bootPreU d0` and the store's mark deposited into the member
  invariant's arm `R`, the code getting `walAbsU ½ (made md [] 0)` for the WAL's live representation (design §3) and
  the index-0 snapshot's receipt.

This is the test of risk R1 at depth two at the level of the Go calls: the store's invariant (inside its spec) and
the member invariant (inside the client's update) both opened at the `os` step's opening with `notCrashed`, both
closed at the commit without it. The walk through `bootstrap`'s Go body between these calls (`TouchDirAll`,
`bootstrapSnapshot`, `Exist`, `Unsaved`, `bootstrapCluster`, `Finalize`, `bootstrapRaft`) moves no abstract state and is
code-level work (K3: `bootstrap.wp_firstG`'s port).

Defs tier: lemmas over the specs taken as hypotheses, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootOps

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section walk
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

variable (K : SkelK GF) (RH WH RU FU : IProp GF) (cl : Cluster) (id : w64) (γw γd γc γt γa : GName)

/-- **`removeBackendDurably` at the member** (I-F; `bootstrap.go:93`, committed at `:314`). -/
theorem removeBackendDurably_member (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hS : dataU.removeBackendDurably.spec D cfg) (hem : IF_removed.law K) (hM : (↑memberUN : CoPset) ⊆ D.M)
    (d0 : DA) (ss : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        D.isDataStoreUS γd ∗ D.snapU γd ss ∗ memberInvU K RH WH RU FU cl id γw γd γc γt γa ∗ bootPreU γd γc d0 }}
      (App (Val (@! removeBackendDurably)) (Val #cfg))
    {{ (err : GoInterface), RET #err;
        ⌜err = GoInterface.nil⌝ ∗ D.isDataStoreUS γd ∗ D.snapU γd ss ∗ bootPreU γd γc d0.removed }} := by
  iintro %Φ ⟨#Hpkg, #Hz, Hs, Hss, #Hmi, Hb⟩ HΦ
  iapply (hS γd ss (fun _ _ => bootPreU (GF := GF) γd γc d0.removed)) $$ [Hs Hss Hb]
  · iframe Hpkg Hz Hs Hss
    iapply memberU_removeUpd K hem RH WH RU FU cl id γw γd γc γt γa d0 D.M hM $$ Hmi Hb
  · inext
    iintro %err ⟨%he, Hs, Hss, %d, Hb⟩
    iapply HΦ
    iframe Hs Hss Hb
    ipureintro; exact he

/-- `walDiscard_member` for any predicate of the error (p2-su-err). -/
theorem walDiscard_memberErr (E : GoInterface → IProp GF) [hE : ∀ e, Persistent (E e)] (W : WalUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hS : walU.Discard.specErr E W cfg) (hdi : IF_discard.law K) (hM : (↑memberUN : CoPset) ⊆ W.M) (d0 : DA)
    (hd0 : d0.db = .none ∧ d0.pend = .none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
        W.walSeenU γw ∗ memberInvU K RH WH RU FU cl id γw γd γc γt γa ∗ bootPreU γd γc d0 }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Discard)) (Val #cfg.Logger'))
        (Val #cfg.DedicatedWALDir'))
    {{ (err : GoInterface), RET #err;
        (⌜err = GoInterface.nil⌝ ∗ W.isWalStoreU γw ∗ bootPreU γd γc d0) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ E err) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ E err ∗ bootPreU γd γc d0) }} := by
  iintro %Φ ⟨#Hpkg, #Hz, Hseen, #Hmi, Hb⟩ HΦ
  iapply (hS γw (fun _ _ => bootPreU (GF := GF) γd γc d0)) $$ [Hseen Hb]
  · iframe Hpkg Hz Hseen
    iapply memberU_discardUpd K hdi RH WH RU FU cl id γw γd γc γt γa d0 hd0 W.M hM $$ Hmi Hb
  · inext
    iintro %err Hr
    iapply HΦ
    icases Hr with (⟨%he, Hs, %w, Hb⟩ | ⟨%he, #He⟩ | ⟨%he, #He, %w, Hb⟩)
    · ileft
      iframe Hs Hb
      ipureintro; exact he
    · iright; ileft
      iframe He
      ipureintro; exact he
    · iright; iright
      iframe He Hb
      ipureintro; exact he

/-- **`wal.Discard` at the member** (I-F; `bootstrap.go:96`, committed at `unsaved.go:114`): the code's pin at a
directory with no backend (`removeBackendDurably` succeeded) makes the commit close the member invariant at `none`
(`IF_discard.law`). -/
theorem walDiscard_member (W : WalUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hS : walU.Discard.spec W cfg) (hdi : IF_discard.law K) (hM : (↑memberUN : CoPset) ⊆ W.M) (d0 : DA)
    (hd0 : d0.db = .none ∧ d0.pend = .none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
        W.walSeenU γw ∗ memberInvU K RH WH RU FU cl id γw γd γc γt γa ∗ bootPreU γd γc d0 }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Discard)) (Val #cfg.Logger'))
        (Val #cfg.DedicatedWALDir'))
    {{ (err : GoInterface), RET #err;
        (⌜err = GoInterface.nil⌝ ∗ W.isWalStoreU γw ∗ bootPreU γd γc d0) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err ∗ bootPreU γd γc d0) }} :=
  walDiscard_memberErr K RH WH RU FU cl id γw γd γc γt γa fmtErrorOk W cfg hS hdi hM d0 hd0

/-- `bootstrapBackend_member` for any predicate of the error (p2-su-err). -/
theorem bootstrapBackend_memberErr (Er : GoInterface → IProp GF) (D : DataUI GF) (W : WalUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hS : dataU.bootstrapBackend.specErr Er D cfg) (hop : IF_open.law K) (hpi : IF_preImage.law K)
    (hwn : walU.isNone.law W (D.M \ ↑memberUN)) (hcert : bootCert.law D)
    (hM : (↑memberUN : CoPset) ⊆ D.M) (d0 : DA) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF) (ss : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        ⌜bootCfgOk cfg⌝ ∗ (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos D.cl ∗ £ 3 ∗
        D.isDataStoreUS γd ∗ D.snapU γd ss ∗ memberInvU K RH WH RU FU cl id γw γd γc γt γa ∗ bootPreU γd γc d0 ∗
        W.isWalStoreU γw ∗ D.openLinkU Lk γr k0 ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
    {{ (bk : Loc) (err : GoInterface), RET (PairV #bk #err);
        (⌜err = GoInterface.nil⌝ ∗ D.isDataStoreO γd ∗ D.snapU γd ss ∗ D.backendU γd bk Lk γr k0 Ir cfg false ∗
          bootPreU γd γc (openStep d0) ∗ W.isWalStoreU γw) ∨
        Er err }} := by
  iintro %Φ ⟨#Hpkg, #Hz, %Hcfg, #Hfg, %Hev, #Htp, Hlc, Hs, Hsn, #Hmi, Hb, Hws, #Hol, HLk, HIr⟩ HΦ
  ihave ⟨Hs, Hcert⟩ := (hcert γd) $$ Hs
  iapply (hS γd ss (fun _ _ => iprop(bootPreU (GF := GF) γd γc (openStep d0) ∗ W.isWalStoreU γw)) Lk γr k0 Ir)
    $$ [Hs Hsn Hb Hws HLk HIr Hlc Hcert]
  · iframe Hpkg Hz Hfg Htp Hs Hsn HLk HIr Hlc Hol
    isplitr; · ipureintro; exact Hcfg
    isplitr; · ipureintro; exact Hev
    isplitr [Hb Hws]
    · iexact Hcert
    iapply memberU_dataUpdPre K RH WH RU FU (W.isWalStoreU γw) cl id γw γd γc γt γa d0 openStep hop
      (fun d => ∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkPreImageU D0) hpi D.M hM (fun w => hwn γw w) $$ Hmi Hb Hws
  · inext
    iintro %bk %err Hr
    iapply HΦ
    icases Hr with (⟨%he, Hs, Hsn, Hbk, %d, Hb, Hws⟩ | He)
    · ileft
      iframe Hs Hsn Hbk Hb Hws
      ipureintro; exact he
    · iright
      iexact He

/-- **`bootstrapBackend(cfg, false)` at the member** (I-F, I-B; `bootstrap.go:103`, `:322-345`; `IF_open.law`; the
open's certificate from `bootCert.law`). The update's pre-`Create` fact (I-F, D3-13) from arm `U` at no WAL
(`memberU_dataUpdPre`: `IF_preImage.law`, and `walU.isNone.law` at the WAL store's handle `isWalStoreU`, which the walk
holds after `Exist`'s `false` or `Discard`, `bootstrap.go:75-96`, and gets back for `Create`). Error arm: the walk's
exit (`dataU.bootstrapBackend.spec`'s note). -/
theorem bootstrapBackend_member (D : DataUI GF) (W : WalUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hS : dataU.bootstrapBackend.spec D cfg) (hop : IF_open.law K) (hpi : IF_preImage.law K)
    (hwn : walU.isNone.law W (D.M \ ↑memberUN)) (hcert : bootCert.law D)
    (hM : (↑memberUN : CoPset) ⊆ D.M) (d0 : DA) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF) (ss : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        ⌜bootCfgOk cfg⌝ ∗ (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos D.cl ∗ £ 3 ∗
        D.isDataStoreUS γd ∗ D.snapU γd ss ∗ memberInvU K RH WH RU FU cl id γw γd γc γt γa ∗ bootPreU γd γc d0 ∗
        W.isWalStoreU γw ∗ D.openLinkU Lk γr k0 ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
    {{ (bk : Loc) (err : GoInterface), RET (PairV #bk #err);
        (⌜err = GoInterface.nil⌝ ∗ D.isDataStoreO γd ∗ D.snapU γd ss ∗ D.backendU γd bk Lk γr k0 Ir cfg false ∗
          bootPreU γd γc (openStep d0) ∗ W.isWalStoreU γw) ∨
        ⌜err ≠ GoInterface.nil⌝ }} :=
  bootstrapBackend_memberErr K RH WH RU FU cl id γw γd γc γt γa errNe D W cfg hS hop hpi hwn hcert hM d0 Lk γr k0 Ir ss

/-- **`wal.Create` at the member** (I-W, I-F, I-S; `bootstrapNewWAL`, `wal.go:102-283`, committed at `pdir.Close`'s
success after `:269`): the code's share and the store's mark deposited into arm `R` (`IF_createMOk.law`, the pin's
backend existing: `openStep_db`), the code getting the WAL's handle, `walAbsU ½ (made md [] 0)` and the index-0
snapshot's receipt (`wal.go:181`), and arm `U`'s `FU` (the data store's `preFinU`, for `Finalize`; I-F, D3-13). At the member's WAL directory `cfg.DedicatedWALDir'` (batch 3 item 2). No
error arm (`bootstrapNewWAL` panics on it: `walU.Create.spec`'s note). -/
theorem walCreate_member [Timeless FU] (W : WalUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hS : walU.Create.spec W cfg) (hmk : IF_createMOk.law K)
    (hM : (↑memberUN : CoPset) ⊆ W.M) (lg : Loc) (mp : GoSlice) (mid cid : w64) (d0 : DA)
    (hdb : d0.db ≠ .none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        mp ↦*□ walMetaEnc mid cid ∗ W.isWalStoreU γw ∗
        memberInvU K RH (W.walHandedU γw) RU FU cl id γw γd γc γt γa ∗ bootPreU γd γc d0 }}
      (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Create)) (Val #lg))
        (Val #cfg.DedicatedWALDir')) (Val #mp))
    {{ (h : Loc) (err : GoInterface), RET (PairV #h #err);
        ⌜err = GoInterface.nil⌝ ∗ W.walHandleU γw h ∗
          walAbsU γw (1 : Qp).half (.made (walMetaEnc mid cid) [] 0) ∗ snapAvailR γa 0 ∗ FU }} := by
  iintro %Φ ⟨#Hpkg, #Hz, #Hmp, Hs, #Hmi, Hb⟩ HΦ
  iapply (hS lg mp mid cid γw
    (fun _ _ => iprop(walAbsU (GF := GF) γw (1 : Qp).half (.made (walMetaEnc mid cid) [] 0) ∗ snapAvailR γa 0 ∗ FU)))
    $$ [Hs Hb]
  · iframe Hpkg Hz Hmp Hs
    iapply memberU_createUpd K hmk RH (W.walHandedU γw) RU FU cl id γw γd γc γt γa (walMetaEnc mid cid) d0 hdb W.M hM
      $$ Hmi Hb
  · inext
    iintro %h %err Hr
    iapply HΦ
    icases Hr with ⟨%he, Hh, %w, Hw⟩
    iframe Hh Hw
    ipureintro; exact he

end walk

end Skel
end etcd_dist
end EtcdGrove
end Perennial
