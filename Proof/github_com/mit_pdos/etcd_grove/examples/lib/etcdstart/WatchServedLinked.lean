/-
`kvWatch_served`, over linked results, moved out of `WatchServed.lean` (2026-11-18) so that
`watchRegAt`, which other definitions name, imports no linked result (CLAUDE.md, "Import tiers").
See `WatchServed.lean`'s header.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.WatchServed
public import Proof.go_etcd_io.etcd.client.v3.Results
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Results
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

/-- **etcd's KV calls and the watch registration at the address** (see the file header); under
`grpcRepliesFit` (`grpc.start'`'s), the mvcc laws `srvWOk_of_up` reads, and v3rpc's method sets. -/
theorem kvWatch_served_tbl [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvcc.api.mvccState_reachable.law (GF := GF)) (s : Loc) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64) (R : v3rpc.WSrv GF)
    (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (Hms : v3rpc.ServerMethodSets)
    (Htb : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ srvServeFacts s E cfg ∗
        kvServeStocks s E γr ∗ grpcUp s E ρ γr wl gs lis addr cid mid R ∗
        kvWlIs ρ.kv wl ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗
        tableAt addr (fun a => iprop(etcdKVAtW wl a E ρ γr cid mid ∗ watchRegAt a s E γr R)) ∗ srvGoRes s := by
  iintro ⟨#Pv3, #Psrv, #Ppb, #Hreq, #Hrd, #HaLb, #Hsf, Hstk, Hup, #Hpin⟩
  -- (no-mode N3 m5a) the store runs (`.on γa`), kept disabled at `au = false`
  ihave %hM := isServerReadM_authOn ρ.kv.au s E γr $$ Hrd
  ihave #HpinM : kvWlIsM ρ.kv.au ρ.kv wl $$ []
  · rw [hau, kvWlIsM_false]; iexact Hpin
  iunfold grpcUp at Hup
  icases Hup with ⟨%C, %q, %p, %pw, %il, %im, %iu, %ims, %is, %svcs, %regs, %sregs, %HC,
    #Hgc, Hgsn, #Hq, #Hkvs, #Hws, #Hil, #Him, #Hiu, #Hims, #His, -, -, Hgo, Hleft, -, #Hics, -⟩
  obtain ⟨HCA, -, Hregs, Hsreg, hRs, hRE, hRw, -, Hnd, HCn⟩ := HC
  imod (kvServeStocks_pools s E γr ⊤) $$ Hstk with ⟨#Hrp, #Hb⟩
  ihave #Hkva := client.kvServerAt_of_is p s C.A cid mid C.n $$ Hkvs
  rw [HCA]
  -- the watch path's server facts (R9), then the `Watch` stream's run contract, which the start
  -- registers (phase 7's switch, SW1)
  have hrb62 : receiptBound GF ≤ 2 ^ 62 := by omega
  haveI := v3rpc.srvWOk_persistent Hp (srvWOf E γr false) R.wsl v3rpc.wsN
  ihave #HWok : v3rpc.srvWOk (srvWOf E γr false) R.wsl v3rpc.wsN $$ []
  · rw [hRw]
    iapply (srvWOk_of_up Hp Hr s E γr cfg C hrb62)
    iframe #
  subst hRs hRE
  ihave #Hwr := v3rpc.etcd_watch_served_chain pw R (srvWOf R.E γr false) ims is γr rfl Htb HL
    Hms.watch_impl $$ []
  · iframe #
  ihave Hgsn := grpcSrvUp_lis gs lis addr _ _ svcs regs sregs $$ Hgsn
  imod (client.etcd_kv_started addr gs q p R.s lis R.E ρ γr wl cid mid C.n il im iu ims is svcs regs
      sregs [v3rpc.watchMethod pw R (srvWOf R.E γr false)] Hregs
      (by intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact Hsreg) (by simp)
      Hrf Hnd hρ HL (client.sint_etcdMaxTxnOps HCn) hau) $$ [Hgsn Hleft]
      with ⟨Hserv, -, -, -, -, -, -, #Hsat, #Htab⟩
  · iframe; iframe #
    isplitl []
    · ipureintro; obtain ⟨γa, h⟩ := hM; rw [h]; intro h'; cases h'
    iintro !>
    imodintro
    iunfold idCred
    ipureintro; exact Hrb
  ihave #Hwl := client.srvWLaws_of_ok (srvWOf R.E γr false) R.wsl v3rpc.wsN $$ HWok
  imodintro
  iframe Hgo
  isplitl [Hserv]
  · iexists _; iexact Hserv
  iunfold tableAt
  iexists _, _, _, _, _
  iframe Hsat
  iintro !> %a #Ha
  try dsimp only
  imod Htab $$ %a Ha with ⟨#Hss, #HPut, #HRange, #HDel, #HTxn, #HCmp⟩
  ihave #Hst := BigSepL.bigSepL_singleton.1 $$ Hss
  try simp only [v3rpc.watchMethod, v3rpc.pbWatchRequestT, v3rpc.pbWatchResponseT]
  imodintro
  isplitr
  · iunfold etcdKVAtW
    iframe #
  iunfold watchRegAt
  iframe #
  ipureintro; simp

/-- **etcd's KV calls and the watch registration at the address** (`kvWatch_served_tbl` at the
address itself). -/
theorem kvWatch_served [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvcc.api.mvccState_reachable.law (GF := GF)) (s : Loc) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64) (R : v3rpc.WSrv GF)
    (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (Hms : v3rpc.ServerMethodSets)
    (Htb : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ srvServeFacts s E cfg ∗
        kvServeStocks s E γr ∗ grpcUp s E ρ γr wl gs lis addr cid mid R ∗
        kvWlIs ρ.kv wl ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗ etcdKVAtW wl addr E ρ γr cid mid ∗
        watchRegAt addr s E γr R ∗ srvGoRes s := by
  iintro H
  imod (kvWatch_served_tbl Hp Hr s E ρ γr wl cfg gs lis addr cid mid R Hrb Hrf hρ HL Hms Htb hau) $$ H
    with ⟨Htok, #Ht, Hgo⟩
  imod (tableAt_self addr _) $$ Ht with ⟨#Hkv, #Hw⟩
  imodintro
  iframe Htok Hkv Hw Hgo

/-- **`kvWatch_served` at no workload restriction** (FIT (A) step 2, #81): the KV calls at the unrestricted
specs (`etcdKVAtW_none`), for the members of clusters pinned at `none`. -/
theorem kvWatch_served0 [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvcc.api.mvccState_reachable.law (GF := GF)) (s : Loc) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64) (R : v3rpc.WSrv GF)
    (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (Hms : v3rpc.ServerMethodSets)
    (Htb : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ srvServeFacts s E cfg ∗
        kvServeStocks s E γr ∗ grpcUp s E ρ γr none gs lis addr cid mid R ∗
        kvWlIs ρ.kv none ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗ etcdKVAt addr E ρ γr cid mid ∗
        watchRegAt addr s E γr R ∗ srvGoRes s := by
  iintro H
  imod (kvWatch_served Hp Hr s E ρ γr none cfg gs lis addr cid mid R Hrb Hrf hρ HL Hms Htb hau) $$ H
    with ⟨Ht, #Hkv, Hw, Hgo⟩
  ihave #Hkv' := etcdKVAtW_none addr E ρ γr cid mid $$ Hkv
  imodintro
  iframe Ht Hkv' Hw Hgo

/-- **`kvWatch_served_tbl` at no workload restriction** (FIT (A) step 2, #81; `etcdKVAtW_none`). -/
theorem kvWatch_served_tbl0 [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvcc.api.mvccState_reachable.law (GF := GF)) (s : Loc) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64) (R : v3rpc.WSrv GF)
    (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (Hms : v3rpc.ServerMethodSets)
    (Htb : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ srvServeFacts s E cfg ∗
        kvServeStocks s E γr ∗ grpcUp s E ρ γr none gs lis addr cid mid R ∗
        kvWlIs ρ.kv none ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗
        tableAt addr (fun a => iprop(etcdKVAt a E ρ γr cid mid ∗ watchRegAt a s E γr R)) ∗ srvGoRes s := by
  iintro H
  imod (kvWatch_served_tbl Hp Hr s E ρ γr none cfg gs lis addr cid mid R Hrb Hrf hρ HL Hms Htb hau) $$ H
    with ⟨Htok, #Ht, Hgo⟩
  imodintro
  iframe Htok Hgo
  iapply tableAt_mono
  iframe Ht
  iintro !> %a ⟨#Ha, #Hw⟩
  imodintro
  iframe Hw
  iapply etcdKVAtW_none $$ Ha

/-! ### The KV calls never refusing (#92, 2026-12-17)

`kvWatch_served_tbl` with the member's table flagging the KV methods (`client.etcd_kv_started_withNR`,
as `kv_served_tblNR_go`): every address serving the table also gives `etcdKVNRAt`, what a client reads
for a write sent at most once. Premise in addition: the member's TLS fallback off (`memberUp_cca`). -/

/-- **`kvWatch_served_tbl` never refusing** (see above). -/
theorem kvWatch_served_tblNR [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvcc.api.mvccState_reachable.law (GF := GF)) (s : Loc) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64) (R : v3rpc.WSrv GF)
    (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (Hms : v3rpc.ServerMethodSets)
    (Htb : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ srvServeFacts s E cfg ∗
        kvServeStocks s E γr ∗ grpcUp s E ρ γr wl gs lis addr cid mid R ∗
        kvWlIs ρ.kv wl ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗
        tableAt addr (fun a => iprop(etcdKVAtW wl a E ρ γr cid mid ∗ watchRegAt a s E γr R ∗
          etcdKVNRAt a)) ∗ srvGoRes s := by
  iintro ⟨#Pv3, #Psrv, #Ppb, #Hreq, #Hrd, #HaLb, #Hsf, Hstk, Hup, #Hpin, #Hcca⟩
  ihave %hM := isServerReadM_authOn ρ.kv.au s E γr $$ Hrd
  ihave #HpinM : kvWlIsM ρ.kv.au ρ.kv wl $$ []
  · rw [hau, kvWlIsM_false]; iexact Hpin
  iunfold grpcUp at Hup
  icases Hup with ⟨%C, %q, %p, %pw, %il, %im, %iu, %ims, %is, %svcs, %regs, %sregs, %HC,
    #Hgc, Hgsn, #Hq, #Hkvs, #Hws, #Hil, #Him, #Hiu, #Hims, #His, -, -, Hgo, Hleft, -, #Hics, #Hunr⟩
  obtain ⟨HCA, -, Hregs, Hsreg, hRs, hRE, hRw, -, Hnd, HCn⟩ := HC
  iunfold srvUnaryNR at Hunr
  icases Hunr with ⟨#Hiu', #Hil', #Him'⟩
  ihave #Hil'' := Hil' $$ %v3rpc.learnerReqOk
  ihave #Him'' := Him' $$ %v3rpc.learnerReqOk
  imod (kvServeStocks_pools s E γr ⊤) $$ Hstk with ⟨#Hrp, #Hb⟩
  ihave #Hkva := client.kvServerAt_of_is p s C.A cid mid C.n $$ Hkvs
  rw [HCA]
  have hrb62 : receiptBound GF ≤ 2 ^ 62 := by omega
  haveI := v3rpc.srvWOk_persistent Hp (srvWOf E γr false) R.wsl v3rpc.wsN
  ihave #HWok : v3rpc.srvWOk (srvWOf E γr false) R.wsl v3rpc.wsN $$ []
  · rw [hRw]
    iapply (srvWOk_of_up Hp Hr s E γr cfg C hrb62)
    iframe #
  subst hRs hRE
  ihave #Hwr := v3rpc.etcd_watch_served_chain pw R (srvWOf R.E γr false) ims is γr rfl Htb HL
    Hms.watch_impl $$ []
  · iframe #
  ihave Hgsn := grpcSrvUp_lis gs lis addr _ _ svcs regs sregs $$ Hgsn
  imod (client.etcd_kv_started_withNR addr gs q p R.s lis R.E ρ γr wl cid mid C.n il im iu ims is svcs regs
      sregs [] [v3rpc.watchMethod pw R (srvWOf R.E γr false)] Hregs
      (by intro m hm; simp at hm) (by intro m hm; simp at hm) (by intro m hm; simp at hm)
      (by intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact Hsreg) (by simp)
      Hrf Hnd hρ HL (client.sint_etcdMaxTxnOps HCn) hau) $$ [Hgsn Hleft]
      with ⟨Hserv, -, -, -, -, -, -, -, -, #Hsat, #Htab⟩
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
  ihave #Hwl := client.srvWLaws_of_ok (srvWOf R.E γr false) R.wsl v3rpc.wsN $$ HWok
  imodintro
  iframe Hgo
  isplitl [Hserv]
  · iexists _; iexact Hserv
  iunfold tableAt
  iexists _, _, _, _, _
  iframe Hsat
  iintro !> %a #Ha
  try dsimp only
  imod Htab $$ %a Ha with ⟨#Hss, #HPut, #HRange, #HDel, #HTxn, #HCmp, -, #HNR⟩
  ihave #Hst := BigSepL.bigSepL_singleton.1 $$ Hss
  try simp only [v3rpc.watchMethod, v3rpc.pbWatchRequestT, v3rpc.pbWatchResponseT]
  imodintro
  isplitl []
  · iunfold etcdKVAtW
    iframe #
  isplitl []
  · iunfold watchRegAt
    iframe #
    ipureintro; simp
  iexact HNR

/-- **`kvWatch_served_tblNR` at no workload restriction** (as `kvWatch_served_tbl0`). -/
theorem kvWatch_served_tblNR0 [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvcc.api.mvccState_reachable.law (GF := GF)) (s : Loc) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64) (R : v3rpc.WSrv GF)
    (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (Hms : v3rpc.ServerMethodSets)
    (Htb : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ srvServeFacts s E cfg ∗
        kvServeStocks s E γr ∗ grpcUp s E ρ γr none gs lis addr cid mid R ∗
        kvWlIs ρ.kv none ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗
        tableAt addr (fun a => iprop(etcdKVAt a E ρ γr cid mid ∗ watchRegAt a s E γr R ∗
          etcdKVNRAt a)) ∗ srvGoRes s := by
  iintro H
  imod (kvWatch_served_tblNR Hp Hr s E ρ γr none cfg gs lis addr cid mid R Hrb Hrf hρ HL Hms Htb hau) $$ H
    with ⟨Htok, #Ht, Hgo⟩
  imodintro
  iframe Htok Hgo
  iapply tableAt_mono
  iframe Ht
  iintro !> %a ⟨#Ha, #Hw, #Hn⟩
  ihave #Ha' := etcdKVAtW_none a E ρ γr cid mid $$ Ha
  imodintro
  iframe #

/-- **`kvWatch_served0` never refusing** (`kvWatch_served_tblNR0` at the address itself). -/
theorem kvWatch_servedNR0 [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvcc.api.mvccState_reachable.law (GF := GF)) (s : Loc) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (gs : Loc) (lis : GoInterface) (addr : GoString) (cid mid : w64) (R : v3rpc.WSrv GF)
    (Hrb : receiptBound GF ≤ 2 ^ 48) (Hrf : grpcRepliesFit) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (Hms : v3rpc.ServerMethodSets)
    (Htb : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ srvServeFacts s E cfg ∗
        kvServeStocks s E γr ∗ grpcUp s E ρ γr none gs lis addr cid mid R ∗
        kvWlIs ρ.kv none ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗ etcdKVAt addr E ρ γr cid mid ∗
        watchRegAt addr s E γr R ∗ etcdKVNRAt addr ∗ srvGoRes s := by
  iintro H
  imod (kvWatch_served_tblNR0 Hp Hr s E ρ γr cfg gs lis addr cid mid R Hrb Hrf hρ HL Hms Htb hau) $$ H
    with ⟨Htok, #Ht, Hgo⟩
  imod (tableAt_self addr _) $$ Ht with ⟨#Hkv, #Hw, #Hn⟩
  imodintro
  iframe Htok Hkv Hw Hn Hgo

end served

end etcdstart
end EtcdGrove
end Perennial
