/-
`storage.NewBackendQuota`'s proof (`server/storage/quota.go:75-124`), over the storage package's facts
(`go_etcd_io.etcd.server.v3.storage.quotaInit`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.NewBackendQuota
public import Spec.go_etcd_io.etcd.server.v3.storage.BackendQuota__Available
public import Spec.go_etcd_io.etcd.server.v3.storage.BackendQuota__Cost
public import Spec.go_etcd_io.etcd.server.v3.storage.passthroughQuota__Available
public import Spec.go_etcd_io.etcd.server.v3.storage.passthroughQuota__Cost
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.github_com.dustin.go_humanize.Bytes
public import Perennial.Spec.sync.Once__Do

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [sync_sem : sync.Assumptions]

theorem storage.NewBackendQuota.wp_proof
    (hAvail : storage.BackendQuota.Available.spec (GF := GF) (hG := hG))
    (hCost : storage.BackendQuota.Cost.spec (GF := GF) (hG := hG))
    (hPAvail : storage.passthroughQuota.Available.spec (GF := GF) (hG := hG))
    (hPCost : storage.passthroughQuota.Cost.spec (GF := GF) (hG := hG))
    (hDo : sync.Once.Do.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG)) :
    storage.NewBackendQuota.spec (GF := GF) (hG := hG) := by
  intro lg cfg be name
  wp_start as ⟨#Hlg, #Hqb⟩
  ihave Hfact : (go_etcd_io.etcd.server.v3.storage.quotaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hfact with ⟨⟨%g, #Hg, #HgSet⟩, ⟨%s1, #Hs1⟩, ⟨%s2, #Hs2⟩, #Honce⟩
  iunfold EtcdGrove.prometheus.metric.gaugeSetSpec at HgSet
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  try wp_auto
  ipersist lg
  ipersist quotaBackendBytesCfg
  ipersist name
  -- quotaBackendBytes.Set(float64(quotaBackendBytesCfg))
  wp_apply HgSet
  try wp_auto
  wp_if_destruct
  · -- cfg < 0: quotaLogOnce.Do(log "disabled backend quota"); return &passthroughQuota{}
    wp_apply (hDo _ iprop(True) iprop(True) _) $$ []
    · iframe #
      iintro %Φ' !> - HΦ'
      try wp_auto
      wp_apply hStr as %f0 -
      try wp_auto
      wp_apply hI64 as %f1 -
      try wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      try wp_auto
      wp_apply hInfo $$ []
      · iframe #
      try wp_auto
      iapply HΦ'; itrivial
    try wp_auto
    wp_alloc p as Hp
    try wp_auto
    iapply HΦ
    iexists p
    ileft
    isplitr
    · ipureintro; rfl
    iunfold apply.isQuota
    iexists _
    isplitr
    · ipureintro; rfl
    isplitr
    · iintro !> %t %r %rm #Hr
      iintro !> %Φ' - HΦ'
      wp_apply hPAvail as %b %Hb
      iapply HΦ'; ipureintro; subst Hb; nofun
    · iintro !> %t %r %rm #Hr
      iintro !> %Φ' - HΦ'
      wp_apply hPCost as %c -
      iapply HΦ'; itrivial
  wp_if_destruct
  · -- cfg = 0: Do(log default); Set(float64(DefaultQuotaBytes)); return &BackendQuota{be, DefaultQuotaBytes}
    wp_apply (hDo _ iprop(True) iprop(True) _) $$ []
    · iframe #
      iintro %Φ' !> - HΦ'
      try wp_auto
      wp_if_destruct
      · try wp_auto
        iapply HΦ'; itrivial
      · wp_apply hStr as %f0 -
        try wp_auto
        wp_apply hI64 as %f1 -
        try wp_auto
        wp_apply hStr as %f2 -
        try wp_auto
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl -
        try wp_auto
        wp_apply hInfo $$ []
        · iframe #
        try wp_auto
        iapply HΦ'; itrivial
    try wp_auto
    wp_apply HgSet
    try wp_auto
    wp_alloc p as Hp
    try iclear be
    iStructNamed Hp
    ipersist be
    ipersist maxBackendBytes
    try wp_auto
    iapply HΦ
    iexists p
    iright
    isplitr
    · ipureintro; rfl
    iunfold apply.isQuota
    iexists _
    isplitr
    · ipureintro; rfl
    isplitr
    · iintro !> %t %r %rm #Hr
      iintro !> %Φ' - HΦ'
      wp_apply (hAvail p be _ t r rm) $$ [] as %b %Hb
      · iframe #
      iapply HΦ'; ipureintro; exact Hb
    · iintro !> %t %r %rm #Hr
      iintro !> %Φ' - HΦ'
      wp_apply (hCost p t r rm) $$ [] as %c -
      · iframe #
      iapply HΦ'; itrivial
  · -- cfg > 0
    wp_apply (hDo _ iprop(True) iprop(True) _) $$ []
    · iframe #
      iintro %Φ' !> - HΦ'
      try wp_auto
      wp_if_destruct
      all_goals
        try
          wp_apply hStr as %w0 -
          try wp_auto
          wp_apply hI64 as %w1 -
          try wp_auto
          wp_apply hBytes as %wsz -
          try wp_auto
          wp_apply hStr as %w2 -
          try wp_auto
          wp_apply hI64 as %w3 -
          try wp_auto
          wp_apply hStr as %w4 -
          try wp_auto
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %wsl -
          try wp_auto
          wp_apply hWarn $$ []
          · iframe #
          try wp_auto
        wp_apply hStr as %f0 -
        try wp_auto
        wp_apply hI64 as %f1 -
        try wp_auto
        wp_apply hBytes as %sz -
        try wp_auto
        wp_apply hStr as %f2 -
        try wp_auto
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl -
        try wp_auto
        wp_apply hInfo $$ []
        · iframe #
        try wp_auto
        iapply HΦ'; itrivial
    try wp_auto
    wp_alloc p as Hp
    try iclear be
    iStructNamed Hp
    ipersist be
    ipersist maxBackendBytes
    try wp_auto
    iapply HΦ
    iexists p
    iright
    isplitr
    · ipureintro; rfl
    iunfold apply.isQuota
    iexists _
    isplitr
    · ipureintro; rfl
    isplitr
    · iintro !> %t %r %rm #Hr
      iintro !> %Φ' - HΦ'
      wp_apply (hAvail p be _ t r rm) $$ [] as %b %Hb
      · iframe #
      iapply HΦ'; ipureintro; exact Hb
    · iintro !> %t %r %rm #Hr
      iintro !> %Φ' - HΦ'
      wp_apply (hCost p t r rm) $$ [] as %c -
      · iframe #
      iapply HΦ'; itrivial

end proof

end EtcdGrove
end Perennial
