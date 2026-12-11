/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4-C; branch `robust-m4-laws/2026-12-09`, not for landing).** `I_comp`'s (`CompRealize.lean`)
`.image w` arms of (2) `boot` and (4) `newServer`, over the components, with the WAL store at a restart in M4-A's
form.

**The WAL keep at a restart (P-C1, a proposal for `CompRealize.lean`, proving-3's).** `compKeep`/`compCode` name the
WAL store as `walStore walStoreN γwa (walRep h) tok` at an open handle `h`; a restart's boot has no handle (the WAL is
opened later, inside `NewServer`, `walHandleStepK`). M4-A's restart store is `walStore walStoreN γw (walRepR a γk γhw)
tok`, `walRepR` the closed arm or `∃ h, walHdlS γhw h ∗ ⌜h.toWalA = a⌝ ∗ walRep h w`. So here `compKeepX`/`compCodeX`
are `compKeep`/`compCode` with the handle binder `h` replaced by the area `a` and the store's names `γk γhw`, the rep by
`RP.Rw L a γk γhw` (`walRepR` at `L`'s heap, `CompLaws.lean`'s `compRP`: the generation `L` is an argument
because `walRepR`'s files are at the generation's heap), and `P.walA L h.toWalA` by `P.walA L a`. Nothing else changes.

The hypotheses (`RestartComp.lean`'s laws, at `I_comp`'s names):
- `walBootR.law` (M4-A): the WAL's closed form `walRepC a w` at the image allocates the restart store.
- `dataBootR.law` (M4-B): `dataIdle … true d ∗ dataCarry … true d` allocate the data store.
- `memBootR.law` (member level): the image rows `compRestI`, `slotProto (.image w)`, the birth's exports, the stores'
  client sides and (2)'s premises give the member invariant at its born arm, raft's crash token and `code`'s rows.
- `newServerR.law`: `NewServer`'s step at the component custody (`hNSC`'s remainder, F-C1).
Proved here: `I_comp_boot_image_X`, `I_comp_newServer_image_X`, over those (no `sorry`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRealize
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartLaws
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MemberDirLent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestart

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (MemberDur DiskImage WalAbs DataAbs absOf DataN DataCl DataG walRepC walStore
  walStoreN walSaved dataBorn dataIdle dataCarry isDataStore)

section laws

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **The restart's parameters of the WAL and data stores** (M4-A's and M4-B's, opaque here): the WAL store's restart
representation at the area `a` and its names `γk γhw` (`walRepR`), the WAL client's side after the allocation
(`ghostVar γwa ½ w` and the pins: what the custody `P.dirC` takes), and the data client's (the closed backend's side at
`run false`). -/
structure RestartP where
  Rw : GooseLocalGS etcdDistGF → WalA etcdDistGF → GName → GName → GName → GName → GName → WalAbs → IProp etcdDistGF
  Wc : WalA etcdDistGF → GName → GName → GName → GName → Perennial.EtcdGrove.Robust.WalRPh → WalAbs → IProp etcdDistGF
  Dc : DataN → DataG → GName → DataAbs → IProp etcdDistGF

/-- **The keep, the WAL store at a restart's form** (P-C1: `compKeep` with `h` ↦ `a γk γhw`, `walRep h` ↦ `RP.Rw L a γk γhw`). -/
def compKeepX (RP : RestartP) (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) (γm : GName) (L : GooseLocalGS etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(memberCrash.memberClusterFacts C ∗
    ∃ (N : CompN) (n : CompRN etcdDistGF) (γt γtw γtm : GName),
      ⌜N.c.dd = cfg.DataDir' ∧ P.walA L n.a ∧ N.c.R = n.a.R ∧ compGeo N.c n.a ∧ n.g.γbn = n.γbn ∧ n.g.γpn = n.γpn⌝ ∗
      isDataStore N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g γt ∗ token (GF := etcdDistGF) γt ∗
      walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(RP.Rw L n.a n.γk n.γhw n.γhw2 n.γnm n.γds w ∗ compWalLife N.γwf n.γbn n.γpn n.g.γwt w))
        (token (GF := etcdDistGF) γtw) ∗ Perennial.EtcdGrove.Robust.walAreaInv n.a ∗ compIdsK C id N.c.γd n.γbn L ∗
        token (GF := etcdDistGF) γtw ∗
      memberInvR (compX C id N.c n.g n.γrl) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) N.γwf N.c.γf γtm n.γnm n.γhw n.γds ∗ token (GF := etcdDistGF) γtm ∗
      P.srvK L N n ∗ token (GF := etcdDistGF) n.γs)

/-- **The code, the WAL store at a restart's form** (P-C1, as `compKeepX`). -/
def compCodeX (RP : RestartP) (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) (γm : GName) (L : GooseLocalGS etcdDistGF) (ds : MemberDur) : IProp etcdDistGF :=
  letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∃ (N : CompN) (n : CompRN etcdDistGF) (γt γtw r : GName) (dsd : DirState) (ρ : ReqNames)
      (E₀ : apply.AEnv etcdDistGF),
    ⌜N.c.dd = cfg.DataDir' ∧ slotDirOf C.ctxs ds dsd ∧ memberNmOk C.γk ρ ∧ srvModeOk dsd ρ.rd.kv ∧
      ρ.rd.raft = ⟨{ C.γ with reg := r }, [], W64 0⟩ ∧ ρ.rd.kv.au = false⌝ ∗
    isDataStore N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g γt ∗
    walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(RP.Rw L n.a n.γk n.γhw n.γhw2 n.γnm n.γds w ∗ compWalLife N.γwf n.γbn n.γpn n.g.γwt w))
      (token (GF := etcdDistGF) γtw) ∗ Perennial.EtcdGrove.Robust.walAreaInv n.a ∗
    P.dirC L N n ρ dsd ∗
    srvRaftLogInv ρ.rd.raft ∗ srvReqIds ρ E₀ id ∗ MemberDir.kvMember ρ E₀)

/-- **(M4-A) The WAL store's allocation at a restart**: the closed form at a saved WAL (`absOf`'s image), a credit and
`notCrashed` give the restart store (its invariant and crash token) and the client's side. (I_comp_crash (b)) The
store's representation carries the lifecycle half `compWalLife` at the member's lifecycle name `γwf`, born at an image
(the birth's `walSaved`, a premise); (P-C2) and code's restart phase `o` of the stores' names `CompRN`. (Ruling (A),
applied by H7-walarm 2026-12-09) The pre also takes the area's crash token `walCrashTok a.W` (passed to
`walStoreR_alloc`, which keeps it in the closed arm `walClosedK`) and the area's invariants `walAreaInv a`, both from
`compDiskI`; the post gives `walAreaInv a` back, for `compKeepX`/`compCodeX`. (walBornG, H7-walarm) The lifecycle half
is at the generation's birth mark `γbn` the law allocates (`walStoreR_alloc` mints `walBornG γbn`: the image is born),
exported ((a′), H7-d11 2026-12-09: persistent, no resource spent) for the data store's guard (`dataBootR.law`). -/
abbrev walBootR.law (RP : RestartP) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (a : WalA etcdDistGF) (w : WalAbs) (γwf : GName) (md : List w8) (γwt : GName),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ walRepC a w -∗ (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := a.W)) -∗
      Perennial.EtcdGrove.Robust.walAreaInv a -∗ walSaved γwf md -∗ £ 1 -∗
      notCrashed (hC := L.goose_crashGS) ={⊤ \ ↑memberRobustN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ Perennial.EtcdGrove.Robust.walAreaInv a ∗
      ∃ (γk γhw γhw2 γnm γds γwa γtw γbn γpn : GName) (o : Perennial.EtcdGrove.Robust.WalRPh),
        walStore (L := atCtx L) walStoreN γwa (fun w => iprop(RP.Rw L a γk γhw γhw2 γnm γds w ∗ compWalLife γwf γbn γpn γwt w))
          (token (GF := etcdDistGF) γtw) ∗
        token (GF := etcdDistGF) γtw ∗ RP.Wc a γk γhw γhw2 γwa o w ∗ Perennial.EtcdGrove.Robust.walBornG γbn ∗
        -- (S0 reshape R3) the run's keep slot's quarter of the unchosen handle (`memBootR.law` takes it); (4(b), H1)
        -- and of the second one-shot
        Perennial.EtcdGrove.Robust.walHdlQ γhw ∗ Perennial.EtcdGrove.Robust.walHdlQ γhw2)

/-- **(M4-B) The data store's allocation at a restart**: the data at rest for a born member and its carry, a credit
and `notCrashed` give `isDataStore` with its token and the client's side; the generation's birth mark `walBornG γbn`
(`walBootR.law`'s export) names the store's guard `g.γbn` ((a′), H7-d11 2026-12-09). -/
abbrev dataBootR.law (RP : RestartP) (P : CompP etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (c : DataN) (γkb : GName) (κ : P.cl.Key) (d : DataAbs) (γbn γpn γwt : GName),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ dataIdle L c (P.cl.at γkb) true d -∗ dataCarry L c (P.cl.at γkb) true d -∗ £ 1 -∗ notCrashed (hC := L.goose_crashGS) -∗
      Perennial.EtcdGrove.Robust.walBornG γbn ={⊤ \ ↑memberRobustN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ ∃ (g : DataG) (γt : GName), ⌜g.γbn = γbn ∧ g.γpn = γpn ∧ g.γwt = γwt⌝ ∗
        isDataStore c (P.cl.atK γkb κ) g γt ∗ token (GF := etcdDistGF) γt ∗ RP.Dc c g γt d)

/-- **(member level) The member's boot at an image** (`slot_boot`'s `.image` arm without the keep slot, plus the
member invariant at its born arm): (2)'s premises, the image rows, the protocol state, the birth's exports, the stores'
client sides at their names `n` (P-C2) and two credits give the member invariant with its token, the run's keep slot
`P.srvK` at a name `γs` it allocates, with its token (I_comp_crash: in place of raft's bare crash token, which the
slot's arms hold; `n.γs` is ignored, the post's names are `n` at `γs`), and `code`'s rows. (Finding 9 (a),
coordinator-E #84 7584437000) It takes the not-born raft state's receipt whole and unlent (`ghostVar n.γrl 1 false`,
allocated by the boot), which the slot's arm (ii) holds. (#92 7607355847, P1) It also takes the two stores and the WAL
area, persistent (`isDataStore`, `walStore`, `walAreaInv`, which the boot's `code` names too): the custody's `.crashed`
arm (`compK`'s `compKCtx`) names them, with the member invariant and the slot it allocates, at the stores' names. -/
abbrev memBootR.law (RP : RestartP) (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (γm : GName) (ws : DiskImage) (N : CompN) (n : CompRN etcdDistGF) (w : WalAbs)
    (d : DataAbs) (md : List w8) (γt γtw : GName),
    N.c.dd = cfg.DataDir' → absOf ws.S w d = .image ws →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto -∗
      etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗
      nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl -∗
      -- (#92 S3 (3), E OK 7615536705) the image's rows at the run's writer `n.ρo` (its key's)
      compRestIAt C id γm n.ρo ws.σ ws.D ws.S -∗ compProto C id γm (.image ws) -∗
      walSaved N.γwf md -∗ dataBorn N.c.γf -∗
      -- (#92 P15 (i-a), E #92 7616260380) the lineage's shot side, carried from the born member's crash (the image
      -- disk's row): the member invariant's born arm keeps it
      P.cl.KBshot N.γkb -∗
      RP.Wc n.a n.γk n.γhw n.γhw2 n.γw n.o w -∗ RP.Dc N.c n.g γt d -∗
      -- (#92 7607355847, P1) the two stores and the WAL area, persistent, for the custody's `.crashed` arm
      -- (`compKCtx`), which names them beside the member invariant and the slot this law allocates
      isDataStore N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g γt -∗
      walStore (L := atCtx L) walStoreN n.γw (fun w' => iprop(RP.Rw L n.a n.γk n.γhw n.γhw2 n.γnm n.γds w' ∗
        compWalLife N.γwf n.γbn n.γpn n.g.γwt w')) (token (GF := etcdDistGF) γtw) -∗
      Perennial.EtcdGrove.Robust.walAreaInv n.a -∗ £ 2 -∗
      -- (S0 reshape R3) the slot's quarter of the unchosen handle (`walBootR.law`'s); (4(b), H1) and of the second
      -- one-shot
      Perennial.EtcdGrove.Robust.walHdlQ n.γhw -∗ Perennial.EtcdGrove.Robust.walHdlQ n.γhw2 -∗
      -- (finding 9 (a), coordinator-E #84 7584437000) the not-born raft state's receipt, whole and unlent, for the
      -- slot's arm (ii) (the boot allocates it)
      ghostVar n.γrl (1 : Qp) false -∗
      -- (#92 D28 (1) C3, E #92 7612904163) the run's floors' authorities (the boot allocates them with `n`): the
      -- stored index's at the image's index, the persisted index's at `0`
      monoNatAuthOwn n.γq 1 (uint.nat (Perennial.EtcdGrove.bkImage.metaIdxOf ws.D)) -∗ monoNatAuthOwn n.γpf 1 0 -∗
      -- (#92 P15 option 2 + 3, E #92 7615977442) the run's payload phase's authority at `0` (for the restart's re-key
      -- `KBrekeyF`, through `compK`'s `.crashed` floors)
      monoNatAuthOwn n.γph 1 0
      ={⊤ \ ↑memberRobustN}=∗
      ∃ (r γtm γs : GName) (dsd : DirState) (ρ : ReqNames) (E₀ : apply.AEnv etcdDistGF),
        ⌜slotDirOf C.ctxs (.image ws) dsd ∧ memberNmOk C.γk ρ ∧ srvModeOk dsd ρ.rd.kv ∧
          ρ.rd.raft = ⟨{ C.γ with reg := r }, [], W64 0⟩ ∧ ρ.rd.kv.au = false⌝ ∗
        memberInvR (compX C id N.c n.g n.γrl) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) N.γwf N.c.γf γtm n.γnm n.γhw n.γds ∗ token (GF := etcdDistGF) γtm ∗
        P.srvK L N { n with γs := γs } ∗ token (GF := etcdDistGF) γs ∗
        P.dirC L N { n with γs := γs } ρ dsd ∗ srvRaftLogInv ρ.rd.raft ∗ srvReqIds ρ E₀ id ∗ MemberDir.kvMember ρ E₀)

/-- **(2) boot's `.image w` arm** (`I_comp_boot_image`'s statement at `compKeepX`/`compCodeX`), over the three laws. -/
theorem I_comp_boot_image_X (RP : RestartP) (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (id : w64) (P : CompP etcdDistGF) (hW : walBootR.law RP) (hD : dataBootR.law RP P)
    (hM : memBootR.law RP C cfg id P) (w : DiskImage) (L : GooseLocalGS etcdDistGF) (γm : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto -∗
      etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗
      nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl -∗
      (I_comp C cfg id P).disk γm L (.image w) -∗ (I_comp C cfg id P).proto γm L (.image w) -∗ £ 4 -∗
      notCrashed (hC := L.goose_crashGS) ={⊤ \ ↑memberRobustN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ compCodeX RP C cfg id P γm L (.image w) ∗
        compKeepX RP C cfg id P γm L) := by
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  simp only [I_comp, compDisk]
  iintro #Hpp #Hcf #Hnb Hd Hp Hlc4 Hnc
  iunfold compDiskI at Hd
  icases Hd with ⟨%N, %a, %wa, %da, %md, ⟨%hdd, %ha, %hR, %hgeo, %habs, %hsl⟩, Hwr, Hct, #Hai, Hdi, Hdc, #Hws, #Hdb,
    HKs, Hrest⟩
  icases (lc_split (n := 1) (m := 3)).1 $$ Hlc4 with ⟨Hl1, Hl3⟩
  icases (lc_split (n := 1) (m := 2)).1 $$ Hl3 with ⟨Hl1', Hl2⟩
  -- (W1 rev.) the removal window's token's name: the stores' payload and the data store agree on it (no window at a
  -- restart: the token is dropped)
  imod token_alloc (GF := etcdDistGF) with ⟨%γwt, -⟩
  imod (hW L a wa N.γwf md γwt) $$ Hwr Hct Hai Hws Hl1 Hnc
    with ⟨Hnc, -, %γk, %γhw, %γhw2, %γnm, %γds, %γwa, %γtw, %γbn, %γpn, %o, #Hwst, Htw, Hwc, #Hbn, Hhq, Hhq2⟩
  -- (#92 D28 (1) C1/C3) the generation's key: the image's writer (`compRestI`'s `ρo`) and the run's floors, fresh
  iunfold compRestI at Hrest
  icases Hrest with ⟨%ρo, Hrest⟩
  imod mono_nat_own_alloc (GF := etcdDistGF) (uint.nat (Perennial.EtcdGrove.bkImage.metaIdxOf w.D)) with ⟨%γq, Hqa, -⟩
  imod mono_nat_own_alloc (GF := etcdDistGF) 0 with ⟨%γpf, Hpfa, -⟩
  -- (#92 P15 option 2 + 3) the run's payload phase, fresh at `0`
  imod mono_nat_own_alloc (GF := etcdDistGF) 0 with ⟨%γph, Hpha, -⟩
  imod (hD L N.c N.γkb (P.cl.keyOf C.γ ρo γq γpf γph) da γbn γpn γwt) $$ Hdi Hdc Hl1' Hnc Hbn
    with ⟨Hnc, %g, %γt, %hgbn, #Hdst, Htt, Hdcl⟩
  obtain ⟨hgb, hgp, hgw⟩ := hgbn
  rcases g with ⟨g1, g2, g3, g4, g5, g6, g7, g8, γbn', γpn', γwt', γtk', g13, g16, g17, g18, g19, g20⟩ -- (H7-dataB's open names; D10 γdt, applied by H7)
  simp only at hgb hgp hgw
  subst hgw
  let g : DataG := ⟨g1, g2, g3, g4, g5, g6, g7, g8, γbn', γpn', γwt', γtk', g13, g16, g17, g18, g19, g20⟩ -- (H7-dataB's open names; D10 γdt, applied by H7)
  -- the stores' names (P-C2); the slot's name `γs` is the member boot's (`memBootR.law` allocates it)
  -- (finding 9 (a)) the not-born raft state's receipt, allocated whole and unlent
  imod ghostVar_alloc (GF := etcdDistGF) false with ⟨%γrl, Hrl⟩
  let n0 : CompRN etcdDistGF := ⟨a, γwa, γk, γhw, γhw2, γnm, γds, o, g, γwa, γbn, γpn, γrl, ρo, γq, γpf, γph⟩
  imod (hM L γm w N n0 wa da md γt γtw hdd habs) $$ Hpp Hcf Hnb Hrest Hp Hws Hdb HKs Hwc Hdcl Hdst Hwst Hai Hl2 Hhq Hhq2
    Hrl Hqa Hpfa Hpha
    with ⟨%r, %γtm, %γs, %dsd, %ρ, %E₀, %hpure, Hminv, Htm, Hsk, Hts, Hdir, #Hsrl, Hids, Hkv⟩
  imodintro
  iframe Hnc
  isplitl [Hdir Hids Hkv]
  · iunfold compCodeX
    iexists N, { n0 with γs := γs }, γt, γtw, r, dsd, ρ, E₀
    isplitr
    · ipureintro; exact ⟨hdd, hpure⟩
    isplitr
    · iExactEq Hdst; rfl
    isplitr
    · iExactEq Hwst; rfl
    isplitr
    · iExactEq Hai; rfl
    isplitl [Hdir]
    · iexact Hdir
    isplitr
    · iExactEq Hsrl; rfl
    iframe
  · iunfold compKeepX
    isplitr
    · iunfold memberCrash.memberClusterFacts; iexact Hcf
    iexists N, { n0 with γs := γs }, γt, γtw, γtm
    isplitr
    · ipureintro; exact ⟨hdd, ha, hR, hgeo, hgb, hgp⟩
    isplitr
    · iExactEq Hdst; rfl
    isplitl [Htt]
    · iexact Htt
    isplitr
    · iExactEq Hwst; rfl
    isplitr
    · iExactEq Hai; rfl
    isplitr
    · iunfold compIdsK; isplitr; · ipureintro; exact hsl
      ileft; iexact Hbn
    iframe

/-- **`NewServer`'s step at an image over the components** (`hNSC`'s remainder at the component custody, F-C1; the
`bootstrap` restart branch over M4-A's and M4-B's specs inside it): `newServer.law`'s image case at `compCodeX`. -/
abbrev newServerR.law (RP : RestartP) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (P : CompP etcdDistGF) : Prop :=
  ∀ (w : DiskImage) (L : GooseLocalGS etcdDistGF) (γm : GName)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc),
    L.goose_go_local_context = lctx →
    @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d boot i -∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
      compCodeX RP (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P γm L (.image w) -∗
      server.MainLogger.nsStepC true (fun _ => True) (fun _ => True) cv lg (d.members.map peerOf)
        (memberNet c.net (dirD d) c.γ) (memberIdD d i) .none (c.view false))

/-- **`NewServer`'s first start over the components** (`newServerR.law`'s twin at `.fresh`, H7-restcrash 2026-12-09,
ledger "`newServerF.law`"): `newServer.law`'s `.fresh` case at `compCode` (no restart form: the store at `walRepR`'s
fresh arm). Discharged at `compPK` by `newServerF_of_specCaseComp` (`RestartGlue.lean`), from `specCaseComp (compK …)
(.fresh cs)` and `bootFirstK.law`. -/
abbrev newServerF.law (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (P : CompP etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (γm : GName)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc),
    L.goose_go_local_context = lctx →
    @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d boot i -∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
      compCode (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P γm L .fresh -∗
      server.MainLogger.nsStepC true (fun _ => True) (fun _ => True) cv lg (d.members.map peerOf)
        (memberNet c.net (dirD d) c.γ) (memberIdD d i) .none (c.view false))

/-- **(4) newServer's `.image w` arm** (`I_comp_newServer_image`'s statement at `compCodeX`), from `newServerR.law`. -/
theorem I_comp_newServer_image_X (RP : RestartP) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (P : CompP etcdDistGF) (hNS : newServerR.law RP c d boot i P) (w : DiskImage) (L : GooseLocalGS etcdDistGF)
    (γm : GName) (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (hL : L.goose_go_local_context = lctx)
    (hT : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads) :
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d boot i -∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
      compCodeX RP (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P γm L (.image w) -∗
      server.MainLogger.nsStepC true (fun _ => True) (fun _ => True) cv lg (d.members.map peerOf)
        (memberNet c.net (dirD d) c.γ) (memberIdD d i) .none (c.view false)) :=
  hNS w L γm cv lg hL hT

end laws


/-! ## `NewServer.specCaseComp` (F-C1 option (ii), E-approved 2026-12-09: DRAFT TEXT, statement only)

The case form `NewServer.spec` converges to by M5 (#84 7558930718: one `NewServer` spec; `specCase`'s slot form
retires): the same triple at a **component custody** `K : CompCustody` in place of `SrvCustody`, with no slot-only
binder. Word for word `specCase` but five rows, each the custody's (`CompCustody`; `CompCustody.ofSrv κ` gives back
`specCase κ` exactly, `specCase_iff_specCaseComp`, so a first start's `.fresh` case and the solo cases are custodies too):
- `rnWalTokLM κ.keeps` ↦ `rnWalTokLM K.keeps` (the loop's keep mode: whether the custody keeps the WAL's stop claim);
- `srvMemberDir κ γ ρ id dd ds` ↦ `K.dir γ ρ id dd ds` (the stores' client sides at the directory state: at `.crashed w`
  the WAL store's half at its saved state and the data store's at `run false`, the image's names);
- `MemberDir.bootContract κ R cfg U γ id N dir ds` ↦ `K.boot R cfg U γ id N dir ds` (persistent: `bootstrap`'s branch
  at `ds` over the stores; at `.crashed`, the restart branch over M4-A's `bootstrapWALFromSnapshot` and M4-B's open);
- `srvDirRun κ ds γ id dd γrn` ↦ `K.run ds γ id dd γrn`, `srvDirErr κ` ↦ `K.err` (F12, #84 7578613231: `run` takes the
  directory state, as `srvDirRun` does: a first start's slot posts `.first true true true`).
`I_comp`'s `P.dirC` is `K.dir`'s instance at the member's names. -/

section specComp
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A component custody** (F-C1 (ii)): the five rows `NewServer.specCase` reads of `SrvCustody`, and (#92 7607355847,
P5/P6) the first start's mode `lent`, which selects the post's built part and stop keep (`MemberDirLent.lean`):
`none` (the default, `ofSrv`'s) a plain start, today's rows; `some RD` a lent (crash-mode) first start, `bootstrap`
opening the backend in crash mode and lending the created WAL (`NewServer.wp_proofLent`), whose built part is at the
backend's crash-mode tag with the loop's token less its WAL view (the lender's), and whose stop keeps the image's
directory row `RD` (code holds only its halves of `srvRestartDirs`). -/
structure CompCustody (GF : BundledGFunctors) where
  dir : SrvRaft → ReqNames → w64 → GoString → DirState → IProp GF
  boot : IProp GF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → SrvRaft → w64 → Nat →
    (w64 → List GoString) → DirState → IProp GF
  run : DirState → SrvRaft → w64 → GoString → RNNames GF → IProp GF
  err : IProp GF
  keeps : Bool
  lent : DirState → Option (IProp GF) := fun _ => none

/-- **`NewServer(cfg)` at a component custody** (DRAFT for E; F-C1 (ii)): `NewServer.specCase` with `K`'s rows; (#92
7607355847, P5/P6) the built part and the stop's keep at `K.lent` (`MemberDir.srvBuiltSK`, `MemberDir.srvKeepK`: today's
`srvBuiltS`, `srvStop.keep` at `none`, by `rfl`). -/
abbrev NewServer.specCaseComp (K : CompCustody GF) (ds : DirState) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64) (ρ : ReqNames)
    (E₀ : apply.AEnv GF) (N : Nat) (γn : NetNames GF) (dir : w64 → List GoString) (m : lease.Mode) (γl : GName)
    (γa : auth.AuthNames) (R : IProp GF),
  srvModeOk ds ρ.rd.kv →
  {{ "#Henv" ∷ MemberDir.envOk ∗
     "#Hcfg" ∷ MemberDir.cfgOk cfg U γ id dir ρ m N ∗
     "#Hboot" ∷ K.boot R cfg U γ id N dir ds ∗
     "Htok" ∷ threadTok ∗
     "Hdir" ∷ K.dir γ ρ id cfg.DataDir' ds ∗
     "#Hsrl" ∷ srvRaftLogInv ρ.rd.raft ∗
     "Hids" ∷ srvReqIds ρ E₀ id ∗
     "Hkv" ∷ MemberDir.kvMember ρ E₀ ∗
     "Hlease" ∷ lease.lessorFresh γl ∗
     "Hauth" ∷ auth.namesFresh γa ∗
     "Hnet" ∷ rafthttp.memberNet γn (srvNet γ) γ.vs id dir ∗ "HR" ∷ R }}
    (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err); R ∗ (
      (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok ∗ K.err) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (γrn : RNNames GF)
          (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64) (A' : List EntryModel) (D' : backend.Data),
          ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ mvcc.api.mvccLeases E.γ = γl ∧ dsStart ds A' D'⌝ ∗
          MemberDir.srvBuiltSK (K.lent ds) (ds matches .fresh _) γa srv γA ci TM E ρ E₀ id γn γk γrn b at₀ A' N
            (rnWalTokLM K.keeps γrn (srvRAddr srv)) ∗
          MemberDir.srvServed srv E cfg ∗
          MemberDir.netUp γn srv id τ ∗
          MemberDir.srvLeaseRun srv E m γ.vs ds D' ∗
          MemberDir.srvKeepK (K.lent ds) srv cfg E γrn γk ∗
          K.run ds γ id cfg.DataDir' γrn) }}

/-- **A slot custody as a component custody**: `SrvCustody`'s five rows. -/
def CompCustody.ofSrv (κ : SrvCustody GF) : CompCustody GF where
  dir := srvMemberDir κ
  boot := MemberDir.bootContract κ
  run := srvDirRun κ
  err := srvDirErr κ
  keeps := κ.keeps
  lent := fun _ => none

/-- **`specCase` is `specCaseComp` at the slot custody's rows**: nothing of `specCase` is outside `specCaseComp`.
`specCase`'s defining lemma until M5 (E, #84 7559884512: `specCaseComp` is `specCase`'s in-place generalization, not a
second spec; at M5 `specCase κ ds := specCaseComp (CompCustody.ofSrv κ) ds` literally, and then `ofSrv` goes). -/
theorem specCase_iff_specCaseComp (κ : SrvCustody GF) (ds : DirState) :
    NewServer.specCase (GF := GF) (hG := hG) κ ds ↔ NewServer.specCaseComp (CompCustody.ofSrv κ) ds :=
  Iff.rfl

end specComp


/-! ## A concrete component custody at the member's names (M4-C round 4) -/

section compK
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
-- (P-C6) the data store's code side `dataCodeF` is stated over the file extension and the backend's assumptions
variable [backend_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

-- `CompRN` (the stores' names) moved to `CompRealize.lean` (P-C2).

/-- **The member-level image rows `NewServer`'s restart reads** beside the stores (today's `srvCrashImageRest` less its
file rows: the image's KV, configuration and log facts at the writer's names; a parameter until the member-level split
of `srvCrashImageRest` is written, `memBootR.law`'s output). (#92 P-M5a, E OK 7623167748) At the stores' names
`(N, n)`: the restart's data-store inputs are at `n.g`, as the kit's removal facts (`dataRmG N.c n.g`) and `compKCtx`'s
store are (M5's rows: `m5Rin`). -/
abbrev ImgRowsK (GF : BundledGFunctors) :=
  CompN → CompRN GF → SrvRaft → ReqNames → w64 → GoString → DirImage → IProp GF

/-- (#92 7607355847, P1) **The custody's persistent context at the stores' names `n`**, in each live `dir` arm of
`compK`: the data store (`isDataStore`, at the client `cl`), the WAL store at its payload (`walRepR` with the lifecycle
half `compWalLife`, as `compKeep`/`compCode` name it) and the WAL area's invariants `walAreaInv`, the member invariant
`memberInvR` at `n` (as `compKeep`'s, at the member `C` and the arm's `id`), and the run's keep slot `srvK N n`. Why:
`NewServer`'s component case needs them at `n` and `dir` was its only view of `n` (D1): `bootstrap`'s first-start
branch takes the two stores at the names code's WAL witness `walRWF n.γw …` is at, `newRaftNode`'s lent start the
member invariant and the slot at `n` (`compLend`), and (D4) the writer `SW n.γs` alone cannot pin the slot to `n`. All
persistent: the producers (`memBootFK_compPK`, `memBootR.law`'s output) hold them in `keep` and duplicate them (the slot
is persistent at the instance, `s0SrvK`; `memBootFK_compPK` takes that as `hSKp`). -/
def compKCtx (C : MemberCl) (id : w64) (N : CompN) (cl : DataClF GF) (n : CompRN GF)
    (srvK : CompN → CompRN GF → IProp GF) : IProp GF :=
  -- (#92 P8 extension, 7608547864) the data store's snapshot map is the member's at `C.γ` (`compDiskI`'s), at both arms
  iprop(⌜C.γ.snapLoc id = some N.c.γd⌝ ∗ ∃ γt γtw γtm : GName, isDataStore N.c (cl.atK N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g γt ∗
    walStore (L := hG.goose_localGS) walStoreN n.γw (fun w => iprop(Perennial.EtcdGrove.Robust.walRepR n.a n.γk n.γhw
        n.γhw2 n.γnm n.γds w ∗ compWalLife N.γwf n.γbn n.γpn n.g.γwt w)) (token γtw) ∗
    Perennial.EtcdGrove.Robust.walAreaInv n.a ∗
    memberInvR (compX C id N.c n.g n.γrl) cl.C ((cl.at N.γkb).KBnone) (cl.KBshot N.γkb) N.γwf N.c.γf γtm n.γnm
      n.γhw n.γds ∗
    srvK N n)

/-- `memberInvR` is an invariant. -/
instance memberInvR_persistent_compK (X : CompExports GF) (Cc : Perennial.EtcdGrove.Robust.CoupleCtx)
    (KBn KBs : IProp GF) (γw γd γt γnm γhw γds : GName) : Persistent (memberInvR X Cc KBn KBs γw γd γt γnm γhw γds) := by
  unfold memberInvR; infer_instance

instance compKCtx_persistent (C : MemberCl) (id : w64) (N : CompN) (cl : DataClF GF) (n : CompRN GF)
    (srvK : CompN → CompRN GF → IProp GF) [hK : Persistent (srvK N n)] :
    Persistent (compKCtx C id N cl n srvK) := by
  unfold compKCtx; infer_instance

/-- (#92 D9/P9) **What a lent first start leaves the custody**, `compK`'s parameter (as `SW`/`SW'`; `compPK`'s callers
fill it): the stop image's directory row `RD` (`CompCustody.lent`: `srvStop.keepL`'s, the data side's, after the
snapshot directory's law, `btfSnapDirF.law`) and what the data side's post leaves `Qs i0 h` at the backend's tag `i0`
and the created WAL `h`. (The keep slot's phase comes back through `run`'s `SW'`: P7's `compLend` gives `Qa νk` the
loop's WAL view and `s0SW'`, code's phase half at `.raft`.) -/
structure CompLentK (GF : BundledGFunctors) where
  RD : IProp GF
  Qs : Fs.Ino → WalH GF → IProp GF
  /-- (#92 D11/P11a) the member's id and data directory, at which the lent rows' keep slot and WAL area are -/
  id : w64
  dd : GoString
  /-- (#92 D12/P12) code's witness of the vacancy's arm at the stores' names: the lent first start's raft vacancy is
  at the arm the keep slot holds the crash token of (S0's: the slot's persistent arm mark, `s0ArmN`) -/
  Vx : CompRN GF → CrashNames → IProp GF

/-- (#92 D11/P11b, 7608323347) **`bootstrap`'s Go-side ties at a first start** (`bootFirstS`'s premises that
`specCaseComp`'s pre does not give: `MemberDir.cfgOk` leaves them in `bootContract` until M2, whose move of them into
`cfgOk` removes this): the configuration's id, peers, contexts, directory and boot log are `bootGo`'s, the URLs
well-formed, `fips140` off. -/
def bootGoTies (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64)
    (dir : w64 → List GoString) (cs : List (List w8)) : Prop :=
  bootGo.idRaftOk cfg U ∧ bootGo.urlsNe U ∧ bootGo.bootURLsPlain U ∧ crypto.fips140.GodebugFips140Off ∧
  bootGo.initMapOk U cfg.InitialClusterToken' ∧ γ.vs = bootGo.ps U cfg.InitialClusterToken' ∧
  (∃ bl : List LogEntry, BootLog (bootGo.ps U cfg.InitialClusterToken')
    (bootGo.ctxs U cfg.InitialClusterToken') bl ∧ γ.boot = LogEntry.toEntries bl 0) ∧
  memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken' ∧
  id = bootGo.id cfg U ∧ cs = bootGo.ctxs U cfg.InitialClusterToken' ∧ dir = bootGo.dir U cfg.InitialClusterToken'


/-- **The component custody at the stores' names `n`** (F-C1 (ii)'s `K`):
- `dir` at `.crashed w`: the restart names, the vacancy, code's WAL witness at the restart's phase with code's
  `walFilesH` (M4-A, `walStoreR_alloc`), code's halves of the data store's two pins (M4-B, `dataBoot_born`), and the
  member's image rows `rows`;
- (P-C6, 2026-12-09, proving-3's rulings 7561178370; shaped to `memBootFK.law` as corrected at ef7e1c715a, #92
  7561551716, which it discharges row for row, `memBootFK_compPK`) `dir` at `.fresh cs`, a start before the member's
  birth: the WAL area's leftovers `compLeftAK n.a c.dd` (`wal.bootResLeftKA`'s three WAL cases, ruling 3: no WAL,
  `Create`'s blank WAL, or one whose name may not be durable; without the area's crash token, which the store's fresh
  arm holds, ruling 1, nor the data directory's path claim and call permission, which are `dataCodeF`'s),
  raft's boot token at the contexts `cs` and the vacancy, the registry at `γ.reg`, empty, code's WAL witness at the
  fresh phase `walRWF … w none` (`walBootF`'s client output; the store's fresh arm holds the WAL at rest and the crash
  token, lent at `wal.Create`), the data store's code side at `first` (`dataCodeF c n.g d` at the state `d` the crash left,
  `dataBootF`'s client output), and the keep slot's writer `SW n.γs`. Raft's initial state and the snapshot map are not
  here (ruling 2): they stay in `memberInvR`'s not-born arm, and `newRaftNode`'s step takes them through the invariant;
- at `.stopped`: `False` (no run of the components keeps a stopped image);
- `boot`: the restart branch's contract `Bt` at `.crashed` (persistent; `bootRestartK.law` says it holds), the first-start
  branch's `BtF` at `.fresh` (P-C6; `bootFirstK.law`);
- `run`: the WAL handle shot, at the current handle (4(b): `walHdlCur`, the first one-shot's or catch-up's reopen's) (the analogue of `srvDirRun`'s phase `.restart true true`); `err`: nothing; keep mode on
  (the first start shoots the handle at `wal.Create`, as the restart does at `wal.Open`).
(P-C2 rev. 2) raft's durable-state slot `CompP.srvK … n.γs`: `dir` holds code's writer at its "before `newRaftNode`" arm
(`SW n.γs`), `run` the slot written at its "raft's durable keep" arm (`SW' n.γs`), as `srvMemberDir (.gen …)` writes
`srvDurKeep` into `srvKeepAt`; both parameters until `NewServer`'s component case is proved (which discharges
`compSrvCrash.law` there).
(P-C6) **The data store's life-long names `c` are a parameter** (`compPK` passes the member's `N.c`): `dataCodeF` is at
the `DataN`, which the per-generation names `CompRN` do not carry (`CompRealize.lean`'s, not ours; `CompP.dirC` takes the
life-long `CompN` beside `n`, so the custody is built per `N`), and copying `c` into `CompRN` would put a life-long name
in every generation's names.
(#92 7607355847, P1) **`compK` takes the member `C`, the life-long names `N` (in place of `N.c` alone), the data client
`cl` and the keep slot `srvK`**, and each live `dir` arm (`.crashed`, `.fresh`) ends with `compKCtx C id N cl n srvK`:
the stores, the WAL area, the member invariant and the slot at `n` (D1, D4: `NewServer`'s component case had no view of
them at `n`).
(#92 S2, E OK 7615424385) **The restart is lent**: `lent (.crashed _) = some RDr`, the restart image's directory row,
which the stop keeps (`srvStop.keepL … RDr`; a crash-mode restart's code holds only its halves of `srvRestartDirs`), and
the built part is `srvBuiltRCL (some ⟨RDr, Tk⟩)` (`MemberDir.srvBuiltSK`'s restart arm); at a lent custody (`Ln = some
L`) the `.crashed` vacancy is at the keep slot's arm (`L.Vx`), as `.fresh`'s (7616046560 item 2(c), E OK 7616101108). -/
def compK (C : MemberCl) (N : CompN) (cl : DataClF GF) (n : CompRN GF) (srvK : CompN → CompRN GF → IProp GF)
    (rows : ImgRowsK GF)
    (Bt : IProp GF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → SrvRaft → w64 → Nat →
      (w64 → List GoString) → DirImage → IProp GF)
    (BtF : IProp GF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → SrvRaft → w64 → Nat →
      (w64 → List GoString) → List (List w8) → IProp GF)
    (SW SW' : GName → IProp GF) (RDr : IProp GF) (Ln : Option (CompLentK GF)) : CompCustody GF where
  dir γ ρ id dd ds := match ds with
    | .crashed w => iprop(⌜restartNames w.ρo ρ ∧ ¬ clusterNoSnap γ.cl⌝ ∗
        (match Ln with
          | none => iprop(∃ x, nodeVacantA γ.cl id x)
          -- (#92 S2, 7616046560 item 2(c), E OK 7616101108) at a lent custody, the vacancy at the keep slot's arm
          -- (`L.Vx`), as `.fresh`'s
          | some L => iprop(∃ x, nodeVacantA γ.cl id x ∗ L.Vx n x)) ∗
        Perennial.EtcdGrove.Robust.walRW n.γw n.γk n.γhw n.γhw2 n.o ∗ walFilesH n.a ∗
        rows N n γ ρ id dd w ∗ SW n.γs ∗ compKCtx C id N cl n srvK ∗
        -- (#92 S3 (4), E OK 7615536705) the run's floors for the first open's re-key (`DataClF.KBrekeyF` at `(C.γ,
        -- n.ρo, n.γq, n.γpf, n.γph)`): the stored index's lower bound at the image's, the persisted index's authority at
        -- `0`; (#92 P15 option 2 + 3, E #92 7615977442) and the key's phase authority at `0`
        monoNatLbOwn n.γq (cl.idx w.D) ∗ monoNatAuthOwn n.γpf 1 0 ∗ monoNatAuthOwn n.γph 1 0)
    | .fresh cs =>
        letI : MemStorReg GF := ⟨γ.reg⟩
        iprop(compLeftAK n.a N.c.dd ∗
          -- (S0 reshape R4, finding 4, coordinator-E #84 7581368028) the vacancy armed, as at `.crashed`: the arm's
          -- crash token is the keep slot's (`compSWAlloc.law` takes it), so a crash before `StartNode` returns it
          nodeBoot γ.cl srvClusterN γ.vs cs id ∗
          (match Ln with
            | none => iprop(∃ x, nodeVacantA γ.cl id x)
            -- (#92 D12/P12) at a lent first start, the vacancy at the keep slot's arm (`L.Vx`)
            | some L => iprop(∃ x, nodeVacantA γ.cl id x ∗ L.Vx n x)) ∗
          memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
          (∃ w : WalAbs, Perennial.EtcdGrove.Robust.walRWF n.γw n.γk n.γhw n.γhw2 w none) ∗
          (∃ d : DataAbs, ⌜d.pend = none⌝ ∗
            (⌜d.db = none ∨ ∃ D, d.db = some D ∧ Perennial.EtcdGrove.bkImage.bkPreImage D⌝ ∨
              -- (#92 H7-gnm, fix (A), applied by H7 2026-12-09) the WAL disjunct: the store's named mark (`walBootF`
              -- mints it on a durably named blank WAL), which `Exist`'s `false` pin refutes (`walCheckedF_noMark`)
              iprop(∃ i : Nat, Perennial.EtcdGrove.Robust.walNamedMark n.γnm i)) ∗
            Perennial.EtcdGrove.Robust.dataCodeF N.c (cl.atK N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g d) ∗
          -- (#92 P15 F-d, E #92 7615595371) the first open's three credits (the boot's `£ 4` less the slot's), for
          -- `bootFirstS`'s pre
          £ 3 ∗
          -- (#92 F14, E OK 7618348864) the run's fresh authorities at `0` (`DataClF.Pk` at the run's key: code's first
          -- payload's input `DataCl.Rk0` at `atK`, `bootFirstS`'s pre), as `.crashed`'s
          monoNatAuthOwn n.γpf 1 0 ∗ monoNatAuthOwn n.γph 1 0 ∗
          SW n.γs ∗ compKCtx C id N cl n srvK ∗
          -- (#92 D8/P8) at a lent first start, the call's raft names are the member's: `newRaftNode`'s lent start
          -- (`compLend`'s `γr.cl = C.γ.cl`) and `NewServer`'s snapshot directory (`wp_proofLent`'s
          -- `γ.snapLoc id = some γd`, at the member's `N.c.γd`)
          -- (#92 D11/P11a) and the stores at the member's id and directories (`bootFirstS`'s area premises,
          -- `compLend`'s `walA`)
          -- (#92 P25, 7609071519, pending coordinator-E) and the data store's image certificate is the call's network
          -- one (`srvNet γ`'s, which `Transport.Start` saves under): the store's snapshot directory, which the lent
          -- `NewServer` takes (P17/P21), is at `cl.imgC`. At M5's client `cl.imgC := srvImageM C.γ`, and the call's
          -- `γ` is `C.γ` up to its storage registry, which the certificate does not name (`compImgTie_reg`)
          ⌜∀ L ∈ Ln, id = L.id ∧ dd = L.dd ∧ γ.cl = C.γ.cl ∧ γ.snapLoc id = some N.c.γd ∧ N.c.dd = dd ∧
            n.a.dir = srvWalDirOf dd ∧ (n.a.r, n.a.jr) ∈ n.a.R ∧ (∃ jd, (dd, jd) ∈ n.a.R ∧ dd ≠ n.a.r) ∧
            n.a.ext = (inferInstance : ExtSemantics Fs.fsExt) ∧ n.g.γbn = n.γbn ∧ n.g.γpn = n.γpn ∧
            (∀ j D, cl.imgC j D = srvImageM γ j D)⌝)
    | .stopped _ => iprop(False)
  boot R cfg U γ id N dir ds := match ds with
    | .crashed w => Bt R cfg U γ id N dir w
    | .fresh cs => match Ln with
      | none => BtF R cfg U γ id N dir cs
      -- (#92 D11/P11b) at a lent first start, with `bootstrap`'s Go-side ties and its peers' network (persistent)
      | some _ => iprop(⌜bootGoTies cfg U γ id dir cs⌝ ∗ (∃ H : http.HttpNet GF, bootNetOk H cfg U) ∗
          BtF R cfg U γ id N dir cs)
    | .stopped _ => iprop(False)
  run ds _ _ dd γrn := iprop(SW' n.γs ∗
    match ds, Ln with
    -- (#92 D9/P9) a lent first start's take-back (`NewServer.wp_proofLent`'s post): `Create`'s shot at the loop's
    -- handle (the current handle's second quarter is the slot's, arm (iii′)), the loop's half of the WAL view at
    -- `rnViewK0`, fresh (`compLend`'s `Qa`, whose phase half is `SW'`'s) and what the data side left (`Ln.Qs`). (#92
    -- 7608668884 P17, route (A)) No snapshot directory crash token: the directory is the data store's, which keeps it
    | .fresh _, some L => iprop((∃ h : WalH GF, Perennial.EtcdGrove.Robust.walHdlS n.γhw h ∗
          ⌜h.toWalA = n.a ∧ γrn.wal.h = h⌝) ∗
        rnWalViewKF γrn.walK rnViewK0 true ∗ (∃ i0 : Fs.Ino, L.Qs i0 γrn.wal.h))
    | _, _ => iprop(∃ h : WalH GF, Perennial.EtcdGrove.Robust.walHdlCur n.γhw n.γhw2 h ∗ ⌜h.toWalA = n.a⌝))
  err := iprop(True)
  keeps := true
  -- (#92 D9/P9) at `Ln = some L` the first start is lent: the stop keeps the data side's directory row `L.RD`;
  -- (#92 S2, E OK 7615424385) the restart is lent: the stop keeps the restart image's directory row `RDr`
  lent ds := match ds, Ln with
    | .fresh _, some L => some L.RD
    | .crashed _, _ => some RDr
    | _, _ => none

/-- **`bootstrap`'s restart branch over the stores holds** (hypothesis; M4-A's composite `bootstrapWALFromSnapshot`
over `walStoreR` and M4-B's restart open, blocked on DataRep D1-D6): its contract `Bt` at every call shape, from the
server package's initialization (as today's `hCCi` from `hCrashC`). `Bt` is the restart branch's triple of
`bootstrap cfg` over `compK`'s `dir`, to be written once M4-A's and M4-B's ops are stated (NOTES.md). -/
abbrev bootRestartK.law
    (Bt : IProp GF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → SrvRaft → w64 → Nat →
      (w64 → List GoString) → DirImage → IProp GF) : Prop :=
  ∀ R cfg U γ id N dir w, isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    Bt R cfg U γ id N dir w

/-- (P-C6) **`bootstrap`'s first-start branch over the stores holds** (hypothesis, `bootRestartK.law`'s twin): its
contract `BtF` at every call shape and contexts `cs`, from the server package's initialization. `BtF` is the
first-start branch's triple of `bootstrap cfg` over `compK`'s `.fresh` `dir` (`bootstrapBackend` fresh,
`bootstrapCluster` new, `bootstrapNewWAL`'s `wal.Create` at the store's fresh arm); it stays a hypothesis until its
CORE-style proof. -/
abbrev bootFirstK.law
    (BtF : IProp GF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → SrvRaft → w64 → Nat →
      (w64 → List GoString) → List (List w8) → IProp GF) : Prop :=
  ∀ R cfg U γ id N dir cs, isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    BtF R cfg U γ id N dir cs

end compK


/-! ## The member's parameters at the custody `compK` (the glue: `RestartGlue.lean`) -/

section nsK

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- (#92 F12, staged swap) **The custody's lent rows at a directory state**: a first start's (`.fresh`) are `o`, every
other state's none. `compPK` passes it to `compK`, so that the member's first start is lent while its restart stays
plain (hSC, `specCaseComp_lentRestart`, is at `none`). -/
def compLnAt {α : Type _} : DirState → Option α → Option α
  | .fresh _, o => o
  | _, _ => none

/-- (#92 F13 (b)) **The lent rows' vacancy arm at the stores' names `n` and the arm `x`**: `L.Vx n x` at a lent
custody, nothing at a plain one (`compSWAlloc.law`'s output, which `compK`'s `.fresh` vacancy takes). -/
def compLentVx : Option (CompLentK etcdDistGF) → CompRN etcdDistGF → CrashNames → IProp etcdDistGF
  | none, _, _ => iprop(True)
  | some Lk, n, x => Lk.Vx n x

/-- **The member's parameters with the custody `compK`** (`CompP.dirC` at some restart names `n`, at raft's names
`ρ.rd.raft.raft`, member `id`'s data directory `dd`; (P-C6) the data store's names `N.c`, the first-start branch's
contract `BtF`). (#92 7607355847, P1) It takes the member `C`, for the custody's member invariant (`compKCtx`). -/
def compPK (C : MemberCl) (cl : DataClF etcdDistGF) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop) (id : w64)
    (dd : GoString) (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF)
    (srvK : GooseLocalGS etcdDistGF → CompN → CompRN etcdDistGF → IProp etcdDistGF)
    (SW SW' : GooseLocalGS etcdDistGF → GName → IProp etcdDistGF)
    -- (#92 F12, staged swap) the first start's lent rows (`compLnAt`: the restart stays plain)
    (Ln : GooseLocalGS etcdDistGF → Option (CompLentK etcdDistGF)) : CompP etcdDistGF where
  cl := cl
  walA := walA
  dirC L N n ρ dsd :=
    -- (#92 S2) `dir` reads no `RDr` (only `lent` does)
    (compK (hG := ⟨G, atCtx L⟩) C N cl n (srvK L) (rows L) (Bt L) (BtF L) (SW L) (SW' L) emp (compLnAt dsd (Ln L))).dir
      ρ.rd.raft.raft ρ id dd dsd
  srvK := srvK

/-- (P-C6) **The run's keep slot allocated at its "before `newRaftNode`" arm** (hypothesis on `compPK`'s parameters
`srvK`/`SW`, which stay parameters until `NewServer`'s component case is proved): at a first start's boot, a fresh
name `γs` with the slot `srvK L N n'` at the stores' names `n' = { n with γs := γs }`, its token, and code's writer
`SW L γs`. With it, `compPK` discharges `memBootFK.law` (`memBootFK_compPK`, `RestartGlue.lean`).
(S0 reshape, coordinator-E #84 7581368028) R2 (finding 2): the slot is at the stores' names `n`, which its arms
name (`n.a`, `n.γhw`, `n.o`), not at `n.γs` alone. R4 (finding 4, d4 #92 7581064707): the allocation takes the arm's
crash token `nodeCrashTok C.γ.cl id x` of the vacancy the custody's `.fresh` dir keeps armed (`nodeVacantA … x`):
every arm of `compSrvCrash.law` gives a crash token, which a slot allocated from nothing could not hold. (Finding 12)
It takes the slot's half of the generation's not-born mark (`walUnbornH n.γbn`, `compWalStore_first` gives it), which
arm (iii) holds: the generation's marks refute it (`compSrvBorn.law`); (R3) and the slot's quarter of the unchosen
handle (`walHdlQ n.γhw`, the WAL store's allocation gives it; (4(b), H1) with the second one-shot's, `walHdlQ n.γhw2`). (S0a) A later credit: a slot shared by the keep and
code is an invariant, whose content a credit takes out from under the later at the crash (`S0Witness.lean`).
(Finding 9 (a), coordinator-E #84 7584437000) It takes the not-born raft state's receipt whole and unlent
(`ghostVar n.γrl 1 false`, the boot allocates it beside the member invariant), which arm (iii) holds: it refutes the
member invariant's lent form (`compX.unborn`'s `ghostVar n.γrl ½ true`) until `newRaftNode` lends the state. -/
abbrev compSWAlloc.law (C : MemberCl) (id : w64)
    (srvK : GooseLocalGS etcdDistGF → CompN → CompRN etcdDistGF → IProp etcdDistGF)
    (SW : GooseLocalGS etcdDistGF → GName → IProp etcdDistGF)
    (Ln : GooseLocalGS etcdDistGF → Option (CompLentK etcdDistGF)) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (x : CrashNames),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ nodeCrashTok C.γ.cl id x -∗ Perennial.EtcdGrove.Robust.walUnbornH n.γbn -∗
      Perennial.EtcdGrove.Robust.walHdlQ n.γhw -∗ Perennial.EtcdGrove.Robust.walHdlQ n.γhw2 -∗
      ghostVar n.γrl (1 : Qp) false -∗ £ 1 ={⊤ \ ↑memberRobustN}=∗
      ∃ γs : GName, srvK L N { n with γs := γs } ∗ token (GF := etcdDistGF) γs ∗ SW L γs ∗
        -- (#92 F13 (b)) at a lent first start, the lent rows' witness of the vacancy's arm `x` (S0's arm mark)
        compLentVx (Ln L) { n with γs := γs } x)

-- `newServerR_of_specCaseComp` (M4-C2): proved in `RestartGlue.lean`.
-- `memBootFK_compPK` (P-C6): proved in `RestartGlue.lean`.

end nsK

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
