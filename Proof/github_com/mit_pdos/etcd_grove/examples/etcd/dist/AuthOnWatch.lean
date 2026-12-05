/- Lean-first (no Rocq counterpart).

**The auth-on view's `Watch/Watch` entry** (#84 part 2, AO2 group 5, `notes/p2-AO.md` "AO2 group 5"): the stream entry
`etcdWatchSvcOn Γ mid` the table will hold at `/etcdserverpb.Watch/Watch` for an auth-on view (AO3), the auth-off
entry's (`etcdWatchSvc`, `S2Interim.lean`) with the auth-on binding.

- **The server's binding, `watchSrvAtVOn`**: `watchSrvAtV`'s at `Γ.kv`, its mode conjuncts at `.on (Γ.au mid)`. The
  fire law, the compaction law and **the persistence law** (`□ ∀ L, W.histLb L -∗ □ W.histLb L`, the standing
  caution: without it an exclusive `histLb` makes the fire law vacuous, `notes/axiom-review/p2-watch-c.md` §2a) are
  unchanged.
- **Requests, `watchUpVOn`**: a create carries `□ authPubLbM (.on (Γ.au mid)) c.bound`, what the member's
  `v3rpc.watchUp` asks at an auth-on server (a client has it from its floor, `authFloorD`'s first conjunct, or at
  bound `0`, `authPubLbM_zero`).
- **Responses, `etcdWatchDnVOn`**: a member's `watchDnT tls` at some TLS fact `tls` with `memberWV (tls R.s) Γ mid`:
  the TLS disjunct of the create's binding refuted (`□ (tls R.s -∗ False)`) and R1. The auth-off entry's `True`
  cannot stay: at `.on` it would satisfy `infoBoundT`'s TLS disjunct and leave the user unbound. A fake choosing
  `tls := fun _ => False` only strengthens what it must show.
- **Server side** (`watchUpOn_M`, `watchDnOn_M`, `watchSrvAtVOn_of_member`): the member's request content from the
  entry's, the entry's response content from the member's (`watchDn` is `watchDnT srvTLSId`: `tls := srvTLSId`),
  and the binding from `isServerReadM true` and `isWatchServer` (`watchSrvAtV_of_member`'s argument at `on = true`).
  The member's `memberWV (srvTLSId s) Γ mid` is a hypothesis, as for the unary entries (R1 waits on the N3 lead).
- **Client side** (`watchCheckV_D`, `watchCreatedV_D`): only a created response carries the create's check
  (`ctrlWatcherT`'s `watchAuthedT`; an events response's `mvccOk` does not: the client relates it to its create
  through the stream, as the in-process `watchCheckOk` does). With the client's floor (`authFloorD` at a bound at
  most the create's) and its token fact (`tokAttV`, `outTokOk`), that check gives `watchCheckedD`'s content: a user
  `userOk` allows, permitted to read the range at `kvAuth Γ.kv L` for a committed `L ⊒ L₀`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnRange
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffWatch

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open authd

section watch
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-! ## The entry -/

/-- **A member's watch server `R` and facts `W`, bound to an auth-on view** (persistent): `watchSrvAtV Γ.kv mid R W`
with the member's auth mode, and its tag's, `.on (Γ.au mid)`. The persistence law stays (see the file header). -/
def watchSrvAtVOn (Γ : DistView) (mid : w64) (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) : IProp GF :=
  iprop(⌜R.mid = mid ∧ R.E.authMode = .on (Γ.au mid)⌝ ∗ auth.modeTag R.tag (.on (Γ.au mid)) ∗
    (□ ∀ (L : mvcc.Log) (Q : KVState → IProp GF), □ W.histLb L -∗
      □ (AU <{ ∃∃ (σ : KVState), etcdKV Γ.kv σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV Γ.kv σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) -∗
      |={⊤}=> ∃ (C : mvcc.Log) (lt : LeaseTable), □ Q (kvStateOf C lt) ∗ ⌜L <+: C⌝) ∗
    (□ ∀ c : Int, W.crevOk c -∗ ⌜c = -1⌝ ∨ kvCmpPermit Γ.kv c) ∗
    (□ ∀ L : mvcc.Log, W.histLb L -∗ □ W.histLb L))

instance watchSrvAtVOn_persistent (Γ : DistView) (mid : w64) (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) :
    Persistent (watchSrvAtVOn Γ mid R W) := by
  unfold watchSrvAtVOn; infer_instance

/-- **The client's content of a watch request, auth on** (`v3rpc.watchUp` at an auth-on member `mid`): the request
restricted, and a create's bound published at the member's auth names. -/
def watchUpVOn (Γ : DistView) (mid : w64) (_i : Nat) (m : v3rpc.WatchReqM) : IProp GF :=
  iprop(⌜v3rpc.watchReqOk m⌝ ∗ (match m with
    | .create c => □ auth.authPubLbM (.on (Γ.au mid)) c.bound
    | _ => iprop(True)))

/-- **The server's content of the `j`-th response `m` of a watch stream `γs`, auth on** (not persistent): a member
`mid`'s `watchDnT` at the stream's token, at a TLS fact `tls` the member refutes, with R1 (`memberWV`), its server
bound to the view (`watchSrvAtVOn`). -/
def etcdWatchDnVOn (Γ : DistView) (mid : w64) (md : GrpcMd) (γs : StreamNames) (j : Nat)
    (m : v3rpc.WatchRespM) : IProp GF :=
  iprop(∃ (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) (tls : Loc → IProp GF),
    watchSrvAtVOn Γ mid R W ∗ memberWV (tls R.s) Γ mid ∗
    v3rpc.watchDnT tls γs R W (auth.mdTokenOf md) j m)

/-- **What a client learns of a watch stream, auth on** (persistent): every response's content gives
`etcdWatchDnVOn`. -/
def etcdWatchSpecVOn (Γ : DistView) (mid : w64) (md : GrpcMd) (γs : StreamNames)
    (Dn : Nat → v3rpc.WatchRespM → IProp GF) : IProp GF :=
  iprop(□ ∀ (j : Nat) (m : v3rpc.WatchRespM), Dn j m -∗ etcdWatchDnVOn Γ mid md γs j m)

instance etcdWatchSpecVOn_persistent (Γ : DistView) (mid : w64) (md : GrpcMd) (γs : StreamNames)
    (Dn : Nat → v3rpc.WatchRespM → IProp GF) : Persistent (etcdWatchSpecVOn Γ mid md γs Dn) := by
  unfold etcdWatchSpecVOn; infer_instance

/-- **etcd's `Watch` stream at an auth-on view**: `/etcdserverpb.Watch/Watch` at the watch messages' wire parts,
requests `watchUpVOn`, responses `etcdWatchDnVOn`, clients' fact `etcdWatchSpecVOn`; no other method. -/
def etcdWatchSvcOn (Γ : DistView) (mid : w64) : GrpcSvc GF := fun name =>
  if name = go!"/etcdserverpb.Watch/Watch" then
    some (.stream ⟨watchReqWire, watchRespWire, watchUpVOn Γ mid, etcdWatchDnVOn Γ mid, etcdWatchSpecVOn Γ mid⟩)
  else none

/-- The entry's specification holds of every stream at its own content (`grpcStreamSvcAt`'s first condition). -/
theorem etcdWatchSpecVOn_own (Γ : DistView) (mid : w64) :
    ⊢ (□ ∀ (md : GrpcMd) (γs : StreamNames),
      etcdWatchSpecVOn (GF := GF) Γ mid md γs (etcdWatchDnVOn Γ mid md γs) : IProp GF) := by
  iintro !> %md %γs
  unfold etcdWatchSpecVOn
  iintro !> %j %m H
  iexact H

/-! ## Server side -/

/-- **The entry's request content gives the member's** at an auth-on member of the view. -/
theorem watchUpOn_M (Γ : DistView) (mid : w64) (R : v3rpc.WSrv GF) (h : R.E.authMode = .on (Γ.au mid))
    (i : Nat) (m : v3rpc.WatchReqM) :
    watchUpVOn (GF := GF) Γ mid i m ⊢ v3rpc.watchUp R i m := by
  unfold watchUpVOn v3rpc.watchUp
  iintro ⟨%Hok, H⟩
  isplitr
  · ipureintro; exact Hok
  cases m with
  | create c =>
    simp only [h]
    iexact H
  | cancel _ => itrivial
  | progress => itrivial
  | other => itrivial

/-- **The member's response content is the entry's** (`watchDn` is `watchDnT srvTLSId`), given the member's facts
(`memberWV` at its TLS fact) and its binding to the view. -/
theorem watchDnOn_M (Γ : DistView) (mid : w64) (s : Loc) (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF)
    (hs : R.s = s) :
    memberWV (srvTLSId s) Γ mid ∗ watchSrvAtVOn Γ mid R W ⊢
      □ ∀ (md : GrpcMd) (γs : StreamNames) (j : Nat) (m : v3rpc.WatchRespM),
        v3rpc.watchDn γs R W (auth.mdTokenOf md) j m -∗ etcdWatchDnVOn Γ mid md γs j m := by
  subst hs
  iintro ⟨#Hm, #Hb⟩ !> %md %γs %j %m H
  rw [v3rpc.watchDn_eq]
  unfold etcdWatchDnVOn
  iexists R, W, srvTLSId
  iframe Hm Hb H

section member
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **An auth-on member's watch server and facts, bound to the view** (`watchSrvAtV_of_member`'s argument at
`on = true`: the facts `etcdstart.srvWOf E γr true`, what `srvWOk_of_readOn` certifies). -/
theorem watchSrvAtVOn_of_member (Γ : DistView) (mid : w64) (s pw : Loc) (E : apply.AEnv GF)
    (γr : ReadNames) (R : v3rpc.WSrv GF) (hmid : R.mid = mid) (hRE : R.E = E)
    (hon : E.authMode = .on (Γ.au mid)) (hk : kvCongr γr.kv Γ.kv) :
    isServerReadM true s E γr ∗ v3rpc.isWatchServer pw R ⊢
      watchSrvAtVOn Γ mid R (etcdstart.srvWOf E γr true) := by
  iintro ⟨#Hrd, #Hw⟩
  ihave #Hc := srvKVCoreM_of_readM true s E γr $$ Hrd
  iunfold v3rpc.isWatchServer at Hw
  icases Hw with ⟨-, -, -, -, -, -, -, -, -, #Hwso⟩
  iunfold v3rpc.watchSrvOk at Hwso
  icases Hwso with ⟨-, -, -, #Htag, -⟩
  have hks : kvSame γr.kv Γ.kv := by
    obtain ⟨h1, h2, h3, h4, -, -, h7, h8, h9, -, -, -⟩ := hk
    exact ⟨h1, h2, h3, h4, h8, h7, h9⟩
  unfold watchSrvAtVOn
  isplitr
  · ipureintro; exact ⟨hmid, by rw [hRE, hon]⟩
  isplitr
  · rw [← hon, ← hRE]; iexact Htag
  isplitr
  · simp only [etcdstart.srvWOf]
    iintro !> %L %Q #HL #Hau
    iunfold srvApi.histLb at HL
    icases HL with ⟨-, %L', %HL', #Hx, -⟩
    ihave %HNx := srvKVCoreM_Nx true E γr $$ Hc
    ihave Hx' : E.Nx L' $$ []
    · rw [HNx]; iexact Hx
    imod srvKVCoreM_fire true E γr Γ.kv hk.1.symm L' Q $$ Hc Hx' Hau with ⟨%C, %lt, -, #HQ, %HC⟩
    imodintro
    iexists C, lt
    iframe HQ
    ipureintro; exact HL'.1.trans HC
  isplitr
  · simp only [etcdstart.srvWOf]
    iintro !> %c Hc'
    iunfold srvApi.crevOk at Hc'
    icases Hc' with ⟨Hc', -⟩
    rw [← kvCmpPermit_same γr.kv Γ.kv hks]
    iexact Hc'
  simp only [etcdstart.srvWOf]
  iintro !> %L #H
  iintro !>
  iexact H

end member

/-! ## Client side -/

/-- **A create's check at the view**: the member's check (`watchAuthedT` at its tag, `.on (Γ.au mid)`, at the bound
`n`), its binding (`memberWV`), the client's floor at `m ≤ n` and its token fact give a user `userOk` allows,
permitted to read the watched range at `kvAuth Γ.kv L` for a committed `L ⊒ L₀` (`watchCheckedD`'s content). -/
theorem watchCheckV_D (Γ : DistView) (γR : ServerRaftNames) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (mid : w64) (L₀ : List EntryModel) (m n : Nat) (hmn : m ≤ n) (tag : GName)
    (T : IProp GF) (tok : Option GoString) (key rangeEnd : GoString) :
    tokAttV Γ.kv.rlog P om tok ∗ authFloorD Γ γR mid L₀ m ∗ memberWV T Γ mid ∗
        auth.modeTag tag (.on (Γ.au mid)) ∗ v3rpc.watchAuthedT tag T tok n key rangeEnd ⊢
      |={⊤}=> ∃ (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (L : List EntryModel), srvReqLogLb γR L ∗
        ⌜userOk P info.Username' ∧ L₀ <+: L ∧
          auth.permitted (kvAuth Γ.kv L) (auth.authInfoM info) (apply.watchKey key) rangeEnd .read⌝ := by
  iintro ⟨#Ha, Hf, #Hm, Htag, Hw⟩
  iunfold v3rpc.watchAuthedT at Hw
  icases Hw with ⟨%M, %info, Htag', Hcl, #Hb⟩
  ihave %hM := auth.modeTag_agree tag M (.on (Γ.au mid)) $$ Htag' Htag
  subst hM
  ihave ⟨%i, %st, Hst, %Hp⟩ := apply.watchClassFrom_on (Γ.au mid) n info key rangeEnd $$ Hcl
  unfold authFloorD
  icases Hf with ⟨-, %L, %i0, %Hi0, -, -, #Hwnd⟩
  have hE : authTieReadMask ⊆ (⊤ : CoPset) ∧ i0 ≤ i := ⟨fun _ _ => CoPset.mem_full, by omega⟩
  ihave Hw' := Hwnd $$ %⊤ %i %st %hE Hst
  imod Hw' with ⟨%L', %HL', HL'⟩
  ihave Hbi := Hb $$ %(rfl)
  ihave #Hh : iprop(hdrBindV Γ.kv.rlog tok ⟨W64 0, info.Username', W64 0⟩) $$ [Hbi]
  · iapply (hdrBindV_of_T T (.on (Γ.au mid)) (Γ.au mid) rfl)
    isplitl []
    · iexact Hm
    rw [← infoBoundT_eq]
    iexact Hbi
  ihave %Hu : iprop(⌜userOk P info.Username'⌝) $$ []
  · iapply (userOk_of_bindV Γ.kv.rlog P om ho tok ⟨W64 0, info.Username', W64 0⟩)
    iframe Ha Hh
  imodintro
  iexists info, L'
  iframe HL'
  ipureintro
  refine ⟨Hu, HL'.1, ?_⟩
  rw [← HL'.2]
  exact Hp.2

/-- **A created response's check at the view**: in the entry's response content (`etcdWatchDnVOn`'s parts, its run
`r` at the bound server `R`), a created, not canceled, answer to the create `c` gives `watchCheckV_D`'s conclusion,
for a client floor at a bound at most `c.bound`. -/
theorem watchCreatedV_D (Γ : DistView) (γR : ServerRaftNames) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (mid : w64) (L₀ : List EntryModel) (m₀ : Nat) (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF)
    (tls : Loc → IProp GF) (r : v3rpc.WRun GF) (hr : r.srv = R) (tok : Option GoString)
    (c : v3rpc.CreateReqM) (m : v3rpc.WatchRespM) (hc : m.canceled = false) (hmn : m₀ ≤ c.bound) :
    tokAttV Γ.kv.rlog P om tok ∗ authFloorD Γ γR mid L₀ m₀ ∗ watchSrvAtVOn Γ mid R W ∗
        memberWV (tls R.s) Γ mid ∗ v3rpc.ctrlWatcherT tls r tok (.create c) m ⊢
      |={⊤}=> ∃ (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (L : List EntryModel), srvReqLogLb γR L ∗
        ⌜userOk P info.Username' ∧ L₀ <+: L ∧
          auth.permitted (kvAuth Γ.kv L) (auth.authInfoM info) (apply.watchKey c.key) c.rangeEnd .read⌝ := by
  subst hr
  iintro ⟨#Ha, Hf, #Hb, #Hm, Hc⟩
  unfold v3rpc.ctrlWatcherT
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  icases Hc with ⟨%i, -, -, -, -, -, -, Hw⟩
  unfold watchSrvAtVOn
  icases Hb with ⟨-, #Htag, -⟩
  iapply (watchCheckV_D Γ γR P om ho mid L₀ m₀ c.bound hmn r.srv.tag (tls r.srv.s) tok c.key c.rangeEnd)
  iframe Ha Hf Hm Htag Hw

end watch

end authon
end etcd_dist
end EtcdGrove
end Perennial
