/-
`kv_served` (etcd's KV calls registered at the address, from `client.etcd_kv_started`, a linked result),
moved out of `Served.lean` (2026-11-18) so that the definitions there (`etcdKVAt`, `srvWOf`), which
specs name, import no linked result (CLAUDE.md, "Import tiers"). See `Served.lean`'s header.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Served
public import Proof.go_etcd_io.etcd.client.v3.ServeFromStart
public import Proof.go_etcd_io.etcd.client.v3.KvStartedNRLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdstart

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section served
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`kv_served_tbl`, with the `GoAttach` resources given back** (decision 1b, 2026-11-24): its post
and the member's `srvGoRes` (the thread token it holds), which the serving thread splits again for
its own client calls (as `kv_lease_served_go`). -/
theorem kv_served_tbl_go [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (wl : Option KVWl) (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64)
    (R : v3rpc.WSrv GF) (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ kvServeStocks s E γr ∗
        grpcUp s E ρ γr wl gs lis addr cid mid R ∗
        kvWlIs ρ.kv wl ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗
        tableAt addr (fun a => etcdKVAtW wl a E ρ γr cid mid) ∗ srvGoRes s := by
  iintro ⟨#Pv3, #Psrv, #Hreq, #Hrd, #HaLb, Hstk, Hup, #Hpin⟩
  -- (no-mode N3 m5a) the store runs (`.on γa`), kept disabled at `au = false`
  ihave %hM := isServerReadM_authOn ρ.kv.au s E γr $$ Hrd
  ihave #HpinM : kvWlIsM ρ.kv.au ρ.kv wl $$ []
  · rw [hau, kvWlIsM_false]; iexact Hpin
  iunfold grpcUp at Hup
  icases Hup with ⟨%C, %q, %p, %pw, %il, %im, %iu, %ims, %is, %svcs, %regs, %sregs, %HC,
    #Hgc, Hgsn, #Hq, #Hkvs, #Hws, #Hil, #Him, #Hiu, #Hims, #His, -, -, Hgo, Hleft, -, #Hics, -⟩
  obtain ⟨HCA, -, Hregs, -, -, -, -, -, Hnd, HCn⟩ := HC
  imod (kvServeStocks_pools s E γr ⊤) $$ Hstk with ⟨#Hrp, #Hb⟩
  ihave #Hkva := client.kvServerAt_of_is p s C.A cid mid C.n $$ Hkvs
  rw [HCA]
  ihave Hgsn := grpcSrvUp_lis gs lis addr _ _ svcs regs sregs $$ Hgsn
  imod (client.etcd_kv_started addr gs q p s lis E ρ γr wl cid mid C.n il im iu ims is svcs regs
      sregs [] Hregs (by intro m hm; simp at hm) (by simp) Hrf Hnd hρ HL (client.sint_etcdMaxTxnOps HCn) hau)
      $$ [Hgsn Hleft]
      with ⟨Hserv, -, -, -, -, -, -, #Hsat, #Htab⟩
  · iframe; iframe #
    isplitl []
    · ipureintro; obtain ⟨γa, h⟩ := hM; rw [h]; intro h'; cases h'
    isplitl []
    · iintro !>
      imodintro
      iunfold idCred
      ipureintro; exact Hrb
    iintro !>
    iapply BigSepL.bigSepL_nil.2
    itrivial
  imodintro
  iframe Hgo
  isplitl [Hserv]
  · iexists _; iexact Hserv
  iunfold tableAt
  iexists _, _, _, _, _
  iframe Hsat
  iintro !> %a #Ha
  try dsimp only
  imod Htab $$ %a Ha with ⟨-, #HPut, #HRange, #HDel, #HTxn, #HCmp⟩
  imodintro
  iunfold etcdKVAtW
  iframe #

/-- **etcd's KV calls registered at every address serving the member's table** (see the file
header; phase 7's switch, SW1, 2026-11-24: relative to the table, `tableAt`, so that a bridge set to
it serves them too, `StartBridge`); under `grpcRepliesFit` (`grpc.start'`'s). -/
theorem kv_served_tbl [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (wl : Option KVWl) (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64)
    (R : v3rpc.WSrv GF) (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ kvServeStocks s E γr ∗
        grpcUp s E ρ γr wl gs lis addr cid mid R ∗
        kvWlIs ρ.kv wl ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗
        tableAt addr (fun a => etcdKVAtW wl a E ρ γr cid mid) := by
  iintro H
  imod (kv_served_tbl_go s E ρ γr wl gs lis addr cid mid R Hrb Hrf hρ HL hau) $$ H with ⟨Htok, #Ht, -⟩
  imodintro
  iframe Htok Ht

/-- **etcd's KV calls registered at the address** (see the file header); under `grpcRepliesFit`
(`grpc.start'`'s). -/
theorem kv_served [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (wl : Option KVWl) (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64)
    (R : v3rpc.WSrv GF) (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ kvServeStocks s E γr ∗
        grpcUp s E ρ γr wl gs lis addr cid mid R ∗
        kvWlIs ρ.kv wl ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗ etcdKVAtW wl addr E ρ γr cid mid := by
  iintro H
  imod (kv_served_tbl s E ρ γr wl gs lis addr cid mid R Hrb Hrf hρ HL hau) $$ H with ⟨Htok, #Ht⟩
  imod (tableAt_self addr _) $$ Ht with #Hkv
  imodintro
  iframe Htok Hkv

/-- **`kv_served`, with the `GoAttach` resources given back** (decision 1b, 2026-11-24): `kv_served`'s
post and the member's `srvGoRes` (`kv_served_tbl_go`). -/
theorem kv_served_go [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (wl : Option KVWl) (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64)
    (R : v3rpc.WSrv GF) (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ kvServeStocks s E γr ∗
        grpcUp s E ρ γr wl gs lis addr cid mid R ∗
        kvWlIs ρ.kv wl ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗ etcdKVAtW wl addr E ρ γr cid mid ∗ srvGoRes s := by
  iintro H
  imod (kv_served_tbl_go s E ρ γr wl gs lis addr cid mid R Hrb Hrf hρ HL hau) $$ H with ⟨Hserv, #Ht, Hgo⟩
  imod (tableAt_self addr _) $$ Ht with #Hkv
  imodintro
  iframe Hserv Hkv Hgo

/-- **`kv_served_go` at no workload restriction** (FIT (A) step 2, #81): the KV calls at the unrestricted
specs (`etcdKVAt`, `etcdKVAtW_none`), for the members of clusters pinned at `none`. -/
theorem kv_served_go0 [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64)
    (R : v3rpc.WSrv GF) (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ kvServeStocks s E γr ∗
        grpcUp s E ρ γr none gs lis addr cid mid R ∗
        kvWlIs ρ.kv none ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗ etcdKVAt addr E ρ γr cid mid ∗ srvGoRes s := by
  iintro H
  imod (kv_served_go s E ρ γr none gs lis addr cid mid R Hrb Hrf hρ HL hau) $$ H with ⟨Hserv, #Hkv, Hgo⟩
  ihave #Hkv' := etcdKVAtW_none addr E ρ γr cid mid $$ Hkv
  imodintro
  iframe Hserv Hkv' Hgo

/-- **`kv_served` at no workload restriction** (`kv_served_go0` without the resources given back). -/
theorem kv_served0 [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64)
    (R : v3rpc.WSrv GF) (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ kvServeStocks s E γr ∗
        grpcUp s E ρ γr none gs lis addr cid mid R ∗
        kvWlIs ρ.kv none ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗ etcdKVAt addr E ρ γr cid mid := by
  iintro H
  imod (kv_served_go0 s E ρ γr gs lis addr cid mid R Hrb Hrf hρ HL hau) $$ H with ⟨Hserv, #Hkv, -⟩
  imodintro
  iframe Hserv Hkv

/-- **`kv_served_tbl` at no workload restriction** (FIT (A) step 2, #81): the table's KV calls at the
unrestricted specs (`etcdKVAtW_none`). -/
theorem kv_served_tbl0 [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64)
    (R : v3rpc.WSrv GF) (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ kvServeStocks s E γr ∗
        grpcUp s E ρ γr none gs lis addr cid mid R ∗
        kvWlIs ρ.kv none ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗
        tableAt addr (fun a => etcdKVAt a E ρ γr cid mid) := by
  iintro H
  imod (kv_served_tbl s E ρ γr none gs lis addr cid mid R Hrb Hrf hρ HL hau) $$ H with ⟨Htok, #Ht⟩
  imodintro
  iframe Htok
  iapply tableAt_mono
  iframe Ht
  iintro !> %a #Ha
  imodintro
  iapply etcdKVAtW_none $$ Ha

/-! ### The KV calls never refusing (#92, 2026-12-17)

`kv_served`'s ghost step with the member's table flagging the KV methods (`client.etcd_kv_started_withNR`):
the KV calls registered as `kv_served` registers them, and never refusing (`etcdKVNRAt`, the flags a client
reads), at every address serving the table. The examples whose clients retry take it in place of
`grpcUp_noRefusal` and `kv_served`. Premises: `kv_served`'s, and the member's TLS fallback off
(`srvCfgFieldAddr s "ClientCertAuthEnabled" ↦□ false`, what `NewServer.spec`'s post gives at a
configuration without it); the interceptors' `srvInterceptorNR` come with `grpcUp` (`srvUnaryNR`). -/

/-- **`kv_served_tbl_go` never refusing** (see above). -/
theorem kv_served_tblNR_go [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (wl : Option KVWl) (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64)
    (R : v3rpc.WSrv GF) (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ kvServeStocks s E γr ∗
        grpcUp s E ρ γr wl gs lis addr cid mid R ∗
        kvWlIs ρ.kv wl ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗
        tableAt addr (fun a => iprop(etcdKVAtW wl a E ρ γr cid mid ∗ etcdKVNRAt a)) ∗ srvGoRes s := by
  iintro ⟨#Pv3, #Psrv, #Hreq, #Hrd, #HaLb, Hstk, Hup, #Hpin, #Hcca⟩
  ihave %hM := isServerReadM_authOn ρ.kv.au s E γr $$ Hrd
  ihave #HpinM : kvWlIsM ρ.kv.au ρ.kv wl $$ []
  · rw [hau, kvWlIsM_false]; iexact Hpin
  iunfold grpcUp at Hup
  icases Hup with ⟨%C, %q, %p, %pw, %il, %im, %iu, %ims, %is, %svcs, %regs, %sregs, %HC,
    #Hgc, Hgsn, #Hq, #Hkvs, #Hws, #Hil, #Him, #Hiu, #Hims, #His, -, -, Hgo, Hleft, -, #Hics, #Hunr⟩
  obtain ⟨HCA, -, Hregs, -, -, -, -, -, Hnd, HCn⟩ := HC
  iunfold srvUnaryNR at Hunr
  icases Hunr with ⟨#Hiu', #Hil', #Him'⟩
  ihave #Hil'' := Hil' $$ %v3rpc.learnerReqOk
  ihave #Him'' := Him' $$ %v3rpc.learnerReqOk
  imod (kvServeStocks_pools s E γr ⊤) $$ Hstk with ⟨#Hrp, #Hb⟩
  ihave #Hkva := client.kvServerAt_of_is p s C.A cid mid C.n $$ Hkvs
  rw [HCA]
  ihave Hgsn := grpcSrvUp_lis gs lis addr _ _ svcs regs sregs $$ Hgsn
  imod (client.etcd_kv_started_withNR addr gs q p s lis E ρ γr wl cid mid C.n il im iu ims is svcs regs
      sregs [] [] Hregs (by intro m hm; simp at hm) (by intro m hm; simp at hm) (by intro m hm; simp at hm)
      (by intro m hm; simp at hm) (by simp) Hrf Hnd hρ HL (client.sint_etcdMaxTxnOps HCn) hau)
      $$ [Hgsn Hleft]
      with ⟨Hserv, -, -, -, -, -, -, -, -, #Hsat, #Htab⟩
  · iframe; iframe #
    isplitl []
    · ipureintro; obtain ⟨γa, h⟩ := hM; rw [h]; intro h'; cases h'
    isplitl []
    · iintro !>
      imodintro
      iunfold idCred
      ipureintro; exact Hrb
    isplitl []
    · iintro !>
      iapply BigSepL.bigSepL_nil.2
      itrivial
    iintro !>
    iapply BigSepL.bigSepL_nil.2
    itrivial
  imodintro
  iframe Hgo
  isplitl [Hserv]
  · iexists _; iexact Hserv
  iunfold tableAt
  iexists _, _, _, _, _
  iframe Hsat
  iintro !> %a #Ha
  try dsimp only
  imod Htab $$ %a Ha with ⟨-, #HPut, #HRange, #HDel, #HTxn, #HCmp, -, #HNR⟩
  imodintro
  iunfold etcdKVAtW
  iframe #

/-- **`kv_served_tbl` never refusing** (`kv_served_tblNR_go` without the resources given back). -/
theorem kv_served_tblNR [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (wl : Option KVWl) (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64)
    (R : v3rpc.WSrv GF) (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ kvServeStocks s E γr ∗
        grpcUp s E ρ γr wl gs lis addr cid mid R ∗
        kvWlIs ρ.kv wl ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗
        tableAt addr (fun a => iprop(etcdKVAtW wl a E ρ γr cid mid ∗ etcdKVNRAt a)) := by
  iintro H
  imod (kv_served_tblNR_go s E ρ γr wl gs lis addr cid mid R Hrb Hrf hρ HL hau) $$ H with ⟨Htok, #Ht, -⟩
  imodintro
  iframe Htok Ht

/-- **`kv_served_go` never refusing** (`kv_served_tblNR_go` at the address). -/
theorem kv_servedNR_go [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (wl : Option KVWl) (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64)
    (R : v3rpc.WSrv GF) (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ kvServeStocks s E γr ∗
        grpcUp s E ρ γr wl gs lis addr cid mid R ∗
        kvWlIs ρ.kv wl ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗ etcdKVAtW wl addr E ρ γr cid mid ∗
        etcdKVNRAt addr ∗ srvGoRes s := by
  iintro H
  imod (kv_served_tblNR_go s E ρ γr wl gs lis addr cid mid R Hrb Hrf hρ HL hau) $$ H with ⟨Hserv, #Ht, Hgo⟩
  imod (tableAt_self addr _) $$ Ht with ⟨#Hkv, #Hnr⟩
  imodintro
  iframe Hserv Hkv Hnr Hgo

/-- **etcd's KV calls registered at the address, never refusing** (#92; `kv_served` with the flags,
`kv_served_tblNR_go`): in place of `grpcUp_noRefusal` and `kv_served`. -/
theorem kv_servedNR [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (wl : Option KVWl) (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64)
    (R : v3rpc.WSrv GF) (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ kvServeStocks s E γr ∗
        grpcUp s E ρ γr wl gs lis addr cid mid R ∗
        kvWlIs ρ.kv wl ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗ etcdKVAtW wl addr E ρ γr cid mid ∗
        etcdKVNRAt addr := by
  iintro H
  imod (kv_servedNR_go s E ρ γr wl gs lis addr cid mid R Hrb Hrf hρ HL hau) $$ H with ⟨Hserv, #Hkv, #Hnr, -⟩
  imodintro
  iframe Hserv Hkv Hnr

/-- **`kv_servedNR_go` at no workload restriction** (as `kv_served_go0`). -/
theorem kv_servedNR_go0 [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64)
    (R : v3rpc.WSrv GF) (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ kvServeStocks s E γr ∗
        grpcUp s E ρ γr none gs lis addr cid mid R ∗
        kvWlIs ρ.kv none ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗ etcdKVAt addr E ρ γr cid mid ∗
        etcdKVNRAt addr ∗ srvGoRes s := by
  iintro H
  imod (kv_servedNR_go s E ρ γr none gs lis addr cid mid R Hrb Hrf hρ HL hau) $$ H
    with ⟨Hserv, #Hkv, #Hnr, Hgo⟩
  ihave #Hkv' := etcdKVAtW_none addr E ρ γr cid mid $$ Hkv
  imodintro
  iframe Hserv Hkv' Hnr Hgo

/-- **`kv_served_tblNR` at no workload restriction** (as `kv_served_tbl0`). -/
theorem kv_served_tblNR0 [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64)
    (R : v3rpc.WSrv GF) (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ kvServeStocks s E γr ∗
        grpcUp s E ρ γr none gs lis addr cid mid R ∗
        kvWlIs ρ.kv none ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗
        tableAt addr (fun a => iprop(etcdKVAt a E ρ γr cid mid ∗ etcdKVNRAt a)) := by
  iintro H
  imod (kv_served_tblNR s E ρ γr none gs lis addr cid mid R Hrb Hrf hρ HL hau) $$ H with ⟨Htok, #Ht⟩
  imodintro
  iframe Htok
  iapply tableAt_mono
  iframe Ht
  iintro !> %a ⟨#Ha, #Hn⟩
  ihave #Ha' := etcdKVAtW_none a E ρ γr cid mid $$ Ha
  imodintro
  iframe #

end served

end etcdstart
end EtcdGrove
end Perennial
