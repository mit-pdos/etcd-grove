/-
(D26 (b) S1, #92 7609291060; d26b 2026-12-11, the hSC lead's (i)) **The robust line's first-start boot without the
snapshot map**: `etcdstart.memberBoot` and `memberBoot_ofK` less their last conjunct, the member's snapshot map
(`∃ γd, ⌜γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 ∅`). The robust line only threads that map through the boot
(`compCodeRows_first`) into the member invariant's not-born map (`compX.unborn`); under S1 the map is the data
store's (`dataIdleFresh`'s rows; at a crash-made `member/snap`, D6's arm 3, inside the snapshot directory's invariant,
possibly with saved snapshots: a peer's snapshot can be saved before the birth, so `memberBoot`'s empty map is not
available there). Copies (proof-internal; no statement of the main tree changes): `memberBootNM` is `memberBoot`'s
text but that conjunct, `memberBootNM_ofK` `memberBoot_ofK`'s proof but its frame `Hsd`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Alloc3
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.AllocN

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdstart

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defsNM
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- (S1) `memberBoot` but the snapshot map (see the file header). -/
def memberBootNM (γ : SrvRaft) (ctxs : List (List w8))
    (ρ : ReqNames) (E₀ : apply.AEnv GF) (Φs : w64 → w64 → List w8 → GName → IProp GF) (id : w64)
    (m : lease.Mode := .none) (lt : LeaseTimeNames := {}) : IProp GF :=
  iprop(⌜ρ.rd.raft = ⟨γ, [], W64 0⟩ ∧
      ρ.rd.kv.c0 = W64 0 ∧ ρ.rd.kv.ch0 = apply.alarmChain true false false ∧
      ρ.rd.kv.log0 = [[], []] ∧
      ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) ∧ Φs ρ.ids.pfx = srvFloorFact E₀ ∧
      -- (R9, 2026-11-07, the `lean` merge) the stand-in's store witness the server's at the read
      -- names (`NewServer.specG`'s premise)
      E₀.Nx = srvApi.kvNx ρ.rd ∧
      -- (2026-11-02, the lease-grant plan's D2) `NewServer`'s premise on a cluster that grants
      -- leases (the open cases, `srvGrantOpen`): `alloc1`'s names grant none; (2026-11-04, the
      -- lease-expiry plan's Part C) as the lease subsystem's sealed premise, (X2) at the mode `m`
      lease.runCfg (GF := GF) ρ.rd.kv.lm m ∧
      -- (no-mode N3 m5a) the deployment's auth setting off (the server runs at auth on, `NewServer.specG`;
      -- its store stays disabled, the KV invariant's `au = false → noAuthEnable`)
      ρ.rd.kv.au = false ∧
      -- (#90, the promise ghost's S3b, pg3) the KV names' lease timing constants `lt`'s (`memberBoot`'s)
      memberLtOk ρ lt⌝ ∗
    -- (auth-lease S4, 2026-11-16) the cluster outside raft's no-snapshot mode (`cluster_alloc`'s)
    ⌜¬ clusterNoSnap γ.cl⌝ ∗
    -- (#90, the promise ghost's S6-b (1), pg12) in the revocable mode the member's registration right as
    -- the claims' spender (`memberBoot`'s)
    (⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id) ∗
    -- (2026-10-27, the server port) the node API's boot token of the member and the server's raft
    -- invariant (until then raft's ghost state, its committed bootstrap log and the term budget)
    (nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗ raftState γ.cl id RaftState.init ∗
      nodeVacant γ.cl id) ∗ srvRaftLogInv ρ.rd.raft ∗
    idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
    -- (etcd-dist D7) the prefix's generators' facts, on the member's machine
    idPfxInv ρ.ids.gen ρ.ids.pfx ∗
    idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ idNoZero ρ.ids ∗
    srvPropMint ρ.rd.raft ρ.ids ∗ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
    idShare ρ.ids ∗ idWaitTok ρ.ids ∗
    -- (R9, 2026-11-07, the `lean` merge; `NewServer.specG`'s) the server's names of the store's
    -- state fresh (until then mvcc's `idxFresh E₀.γ.idx`) and the read names' certificate map
    -- (until then the store's, `ρ.rd.kv.cok = E₀.γ.cok`)
    srvApi.newServerStoreFreshA E₀.γs ∗
    ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
    ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
    srvReadNamesFreshNK ρ.rd ∗ srvLateFresh ρ ∗ kvInv ρ.rd.raft ρ.rd.kv ∗
    -- (#90 R2, coordinator-E #84 7645143748) the member's tie to the cluster's KV-names pin (`isServerReqM`'s)
    srvKvTie ρ.rd.raft.raft ρ.rd.kv ∗
    -- (2026-10-27, the server port) the member's storage registry, empty, at the names' (`SrvRaft.reg`;
    -- until then `newServer` allocated it): a member's `bootstrap` joins its own
    ghostMapAuth γ.reg 1 (∅ : GMap Loc MemStorNamesRec))

end defsNM

section allocNM
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- (S1) `memberBoot_ofK` but the snapshot map (see the file header). -/
theorem memberBootNM_ofK (γ : SrvRaft) (ps : List w64) (ctxs : List (List w8)) (reg : GName)
    (issued cnt wn fs gen : GName) (γk : KVNames) (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (id : w64) (γm : mvcc.api.MvccName) (γs : srvApi.KVSNames) (cok rev : GName) (x : GName)
    (Hx : x = γs.slog)
    (Hiss : γk.ids.issued = issued) (Hwn : γk.ids.wn = wn) (Hfs : γk.ids.fs = fs)
    (Hgen : γk.ids.gen = gen)
    (Hc0 : γk.c0 = W64 0)
    (Hch : γk.ch0 = apply.alarmChain true false false) (Hlog : γk.log0 = [[], []]) (Hau : γk.au = false)
    (Hvs : γ.vs = ps)
    -- (lease-mono3, 2026-11-06, Scope §1) the cluster's lease mode `lm`; (step 2, 2026-11-14;
    -- until then `lm ≠ .revocable`) in the revocable mode the member's prefix one of the cluster's
    -- grant prefixes, which meet their condition (`kvPfxOk`)
    (lm : lease.Mode) (hrun : lease.runCfg (GF := GF) lm lm)
    (Hklg : γk.lm = lm) (hpfx : lm = .revocable → idPfxOf (W16 (uint.Z id)) ∈ γk.gps)
    (hpo : kvPfxOk γk)
    (HΦ : Φs (idPfxOf (W16 (uint.Z id))) = srvFloorFacts (GF := GF) γs.slog)
    -- (auth-lease S4, 2026-11-16) the cluster outside raft's no-snapshot mode
    (Hns : ¬ clusterNoSnap γ.cl) (n : Nat)
    -- (#90 pg3) the cluster's lease timing constants `lt`'s
    (lt : LeaseTimeNames) (Hlt : kvLtOk γk lt) :
    ⊢ srvRaftLogInv (⟨γ, [], W64 0⟩ : ServerRaftNames) -∗
      idClusterInv issued cnt wn fs gen srvFloorFacts -∗ (W64 0) ↪[issued]□ (none : Option IdClaimV) -∗
      srvPropMint ⟨γ, [], W64 0⟩ γk.ids -∗ srvRdCtxInv ⟨γ, [], W64 0⟩ issued -∗
      kvInv ⟨γ, [], W64 0⟩ γk -∗ srvKvPin γ γk -∗
      ((idPfxOf (W16 (uint.Z id)), n) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
        idKeyFactAt fs (idPfxOf (W16 (uint.Z id)), n) x ∗
        (nodeBoot γ.cl srvClusterN ps ctxs id ∗ raftState γ.cl id RaftState.init ∗
          nodeVacant γ.cl id)) -∗
      idWaitTokAt wn (idPfxOf (W16 (uint.Z id)), n) -∗
      ghostMapAuth reg 1 (∅ : GMap Loc MemStorNamesRec) -∗
      srvApi.newServerStoreFreshA γs -∗ ghostMapAuth cok 1 (∅ : GMap w64 mvcc.Log) -∗
      ghostMapAuth rev 1 (∅ : GMap w64 Unit) -∗
      -- (etcd-dist D7) its prefix's generators' facts, on its machine
      idPfxInv gen (idPfxOf (W16 (uint.Z id))) -∗
      -- (#90 pg12, S6-b (1)) in the revocable mode its registration right as the claims' spender
      (⌜lm = .revocable⌝ -∗ spRight γk id) ==∗
      ∃ ρ : ReqNames, ⌜ρ.rd.kv.st = γk.st ∧ ρ.rd.kv.c0 = γk.c0 ∧ ρ.rd.kv.ch0 = γk.ch0 ∧
        ρ.rd.kv.log0 = γk.log0 ∧ kvSame ρ.rd.kv γk ∧ kvCongr ρ.rd.kv γk ∧ ρ.ids.gen = γk.ids.gen⌝ ∗
        memberBootNM { γ with reg := reg } ctxs ρ (env₀ γm γs rev (srvApi.kvNx ρ.rd)) Φs id
          lm lt := by
  subst Hx
  iintro #Hsrl #Hcl #H0 #Hpm #Hrc #Hkv #Hkvp ⟨Hp, #Hkf, Hnb⟩ Hwt0 Hreg Hidx Hcok Hrev #Hpi Hsp
  ihave #Hkv' := kvInv_reg γ reg γk $$ Hkv
  -- (one-spec M1, decision 3) the cluster's rows at the cluster's KV names, for the member's bundle
  ihave #Hclk : idClusterInv γk.ids.issued cnt γk.ids.wn γk.ids.fs γk.ids.gen srvFloorFacts $$ []
  · rw [Hiss, Hwn, Hfs, Hgen]; iexact Hcl
  ihave #Hpik : idPfxInv γk.ids.gen (idPfxOf (W16 (uint.Z id))) $$ []
  · rw [Hgen]; iexact Hpi
  ihave #Hkfk : idKeyFactAt γk.ids.fs (idPfxOf (W16 (uint.Z id)), n) γs.slog $$ []
  · rw [Hfs]; iexact Hkf
  ihave #H0k : idNoZero γk.ids $$ []
  · iunfold idNoZero; rw [Hiss]; iexact H0
  imod (srvMemberBoot_allocK (GF := GF) { γ with reg := reg } cnt γk id cok γs.slog n
    (fun h => hpfx (Hklg.symm.trans h)) hpo) $$ Hkv' Hclk Hpik Hkfk H0k Hp
    [Hwt0] with ⟨%ρ, %Hρ, #Hkvρ, Hnk, Hlw, Hmem⟩
  · rw [Hwn]; iexact Hwt0
  obtain ⟨hraft, hst, hc0', hch', hlog', hcok, hiss', hcnt, hpfx, hrl', hcr', hklg', hwn', hfs', hinc',
    hgen', hcg, hau'⟩ := Hρ
  icases idutil.idMember_elim ρ.ids γs.slog _ srvFloorFacts $$ Hmem with ⟨%-, #Hcl', #Hpi', #Hkf', #H0', Hsh, Hwt⟩
  -- (#90 pg12) the registration right at the member's KV names (the cluster's lease timing names, `kvCongr`)
  ihave Hsp : ⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id $$ [Hsp]
  · iintro %h
    have hsp : spRight (GF := GF) ρ.rd.kv id = spRight γk id := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlt'⟩ := hcg
      unfold spRight; rw [hlt']
    rw [hsp]
    iapply Hsp
    ipureintro; rw [← Hklg, ← hklg']; exact h
  imodintro
  iexists ρ
  isplitr
  · ipureintro; exact ⟨hst, hc0', hch', hlog', ⟨hst, hc0', hch', hlog', hrl', hcr'⟩, hcg, hgen'⟩
  -- (#90 R2) the member's tie to the cluster's KV-names pin, at its KV names (`kvCongr` to the cluster's)
  ihave #Hktie : srvKvTie { γ with reg := reg } ρ.rd.kv $$ []
  · iapply (srvKvTie_congr (γ := { γ with reg := reg }) hcg hau')
    iapply srvKvTie_of_pin
    have e : srvKvPin (GF := GF) { γ with reg := reg } γk = srvKvPin γ γk := rfl
    rw [e]; iexact Hkvp
  iunfold memberBootNM
  simp only [env₀]
  rw [hiss', hcnt, hraft, Hiss]
  rw [← srvPropMint_congr _ γk.ids ρ.ids (by rw [hiss', Hiss])]
  ihave #Hsrl' := srvRaftLogInv_reg γ reg $$ Hsrl
  ihave #Hpm' := srvPropMint_reg γ reg γk.ids $$ Hpm
  ihave #Hrc' := srvRdCtxInv_reg γ reg issued $$ Hrc
  ihave Hnb' : nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗ raftState γ.cl id RaftState.init ∗
      nodeVacant γ.cl id $$ [Hnb]
  · rw [Hvs]; iexact Hnb
  rw [hcok]
  iframe Hnb' Hsrl' Hcl' Hpi' Hkf' Hpm' Hrc' Hsh Hidx Hcok Hrev Hnk Hlw Hkvρ Hktie Hwt Hreg Hsp
  isplitr
  · ipureintro
    refine ⟨rfl, by rw [hc0', Hc0], by rw [hch', Hch], by rw [hlog', Hlog],
      hpfx, ?_, trivial,
      (by rw [hklg', Hklg]; exact hrun), by rw [hau', Hau], memberLtOk_of_kvCongr hcg Hlt⟩
    rw [hpfx]; exact HΦ
  isplitr
  · ipureintro; exact Hns
  iexact H0'

end allocNM

end etcdstart
end EtcdGrove
end Perennial
