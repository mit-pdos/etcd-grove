package n1b4pinrereview

// A Go mirror of the Lean request model at 6b84692f7d: `apply.internalRaftRequestIs` and the
// predicates it reaches, as a FUNCTION of the heap (`irrModel`). It returns ok=false where the
// predicate holds of no model. Every rule names the Lean conjunct it mirrors.
//
// The point of writing it as a function: Question 1 (one heap, two models) is answered "no" for a
// field exactly when the Lean predicate pins that model component to a heap cell; the mirror has
// to read every component off the heap, so a component the predicate left free would have no
// line to compute it from. The comments mark where each component comes from.

import (
	"fmt"
	"strings"

	"go.etcd.io/etcd/api/v3/authpb"
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/membershippb"
)

// ufWireCheck: whether ownPermW's ufWire conjunct is mirrored (condition_test.go turns it off).
var ufWireCheck = true

type mb struct {
	sb strings.Builder
	ok bool
}

func (m *mb) f(format string, a ...any) { fmt.Fprintf(&m.sb, format, a...) }
func (m *mb) fail(why string)          { m.ok = false; m.f("<FAIL:%s>", why) }

// txn.rangeEndOf sl e: [] if nil, [0] if empty non-nil, e otherwise; plus the predicates' last
// conjunct `esl = slice.nil ∨ e ≠ []`.
func (m *mb) rangeEnd(b []byte) {
	if b != nil && len(b) == 0 {
		m.fail("non-nil empty range end")
		return
	}
	m.f("re=%q", b)
}

// txn.rangeRequestIs: o = rangeOpOf k (rangeEndOf esl e) rev limit order target ser ko co minM maxM minC maxC
func (m *mb) rangeReq(r *pb.RangeRequest) {
	if r == nil {
		m.fail("nil range")
		return
	}
	m.f("Range{k=%q ", r.Key)
	m.rangeEnd(r.RangeEnd)
	sortSet := r.SortOrder != 0 || r.SortTarget != 0
	m.f(" rev=%d lim=%d ord=%d tgt=%d sortSet=%v ser=%v ko=%v co=%v %d %d %d %d}",
		r.Revision, r.Limit, int64(r.SortOrder), int64(r.SortTarget), sortSet, r.Serializable,
		r.KeysOnly, r.CountOnly, r.MinModRevision, r.MaxModRevision, r.MinCreateRevision,
		r.MaxCreateRevision)
}

// txn.putRequestIs: o = putOpOf k v lease pk iv il
func (m *mb) putReq(p *pb.PutRequest) {
	if p == nil {
		m.fail("nil put")
		return
	}
	m.f("Put{k=%q v=%q l=%d pk=%v iv=%v il=%v}", p.Key, p.Value, p.Lease, p.PrevKv, p.IgnoreValue,
		p.IgnoreLease)
}

// txn.deleteRangeRequestIs: o = deleteOpOf k (rangeEndOf esl e) pk
func (m *mb) delReq(d *pb.DeleteRangeRequest) {
	if d == nil {
		m.fail("nil delete")
		return
	}
	m.f("Del{k=%q ", d.Key)
	m.rangeEnd(d.RangeEnd)
	m.f(" pk=%v}", d.PrevKv)
}

// txn.compareIs + compareUnionAt (with the N1b-4 pin): Result ↦□ op.code (0..3), Target ↦□
// target.code (0..4), Key, RangeEnd, TargetUnion: nil, or the wrapper of the target's type
// (not a typed nil). num/val: the target's operand from the wrapper (0 / [] for nil), the
// unused one PINNED (num = 0 for VALUE, val = [] otherwise).
func (m *mb) compare(c *pb.Compare) {
	if c == nil {
		m.fail("nil compare")
		return
	}
	if c.Result < 0 || c.Result > 3 {
		m.fail("result code")
		return
	}
	if c.Target < 0 || c.Target > 4 {
		m.fail("target code")
		return
	}
	m.f("Cmp{op=%d tgt=%d k=%q ", c.Result, c.Target, c.Key)
	m.rangeEnd(c.RangeEnd)
	var num int64
	var val []byte
	switch c.Target {
	case pb.Compare_VALUE:
		switch u := c.TargetUnion.(type) {
		case nil:
		case *pb.Compare_Value:
			if u == nil {
				m.fail("typed nil")
				return
			}
			val = u.Value
		default:
			m.fail("union of another target")
			return
		}
		num = 0 // pin
	case pb.Compare_VERSION:
		switch u := c.TargetUnion.(type) {
		case nil:
		case *pb.Compare_Version:
			if u == nil {
				m.fail("typed nil")
				return
			}
			num = u.Version
		default:
			m.fail("union of another target")
			return
		}
		val = nil // pin
	case pb.Compare_CREATE:
		switch u := c.TargetUnion.(type) {
		case nil:
		case *pb.Compare_CreateRevision:
			if u == nil {
				m.fail("typed nil")
				return
			}
			num = u.CreateRevision
		default:
			m.fail("union of another target")
			return
		}
	case pb.Compare_MOD:
		switch u := c.TargetUnion.(type) {
		case nil:
		case *pb.Compare_ModRevision:
			if u == nil {
				m.fail("typed nil")
				return
			}
			num = u.ModRevision
		default:
			m.fail("union of another target")
			return
		}
	case pb.Compare_LEASE:
		switch u := c.TargetUnion.(type) {
		case nil:
		case *pb.Compare_Lease:
			if u == nil {
				m.fail("typed nil")
				return
			}
			num = u.Lease
		default:
			m.fail("union of another target")
			return
		}
	}
	m.f(" num=%d val=%q}", num, val)
}

// txn.requestOpIsW: not nil; Request the wrapper of the op's kind holding a non-nil request.
func (m *mb) reqOp(o *pb.RequestOp) {
	if o == nil {
		m.fail("nil RequestOp")
		return
	}
	switch r := o.Request.(type) {
	case *pb.RequestOp_RequestRange:
		if r == nil {
			m.fail("typed nil")
			return
		}
		m.f("get:")
		m.rangeReq(r.RequestRange)
	case *pb.RequestOp_RequestPut:
		if r == nil {
			m.fail("typed nil")
			return
		}
		m.f("put:")
		m.putReq(r.RequestPut)
	case *pb.RequestOp_RequestDeleteRange:
		if r == nil {
			m.fail("typed nil")
			return
		}
		m.f("del:")
		m.delReq(r.RequestDeleteRange)
	case *pb.RequestOp_RequestTxn:
		if r == nil {
			m.fail("typed nil")
			return
		}
		m.f("txn:")
		m.txn(r.RequestTxn)
	default:
		m.fail("empty oneof")
	}
}

// txn.txnRequestIsW: not nil; comparesIs (lengths equal, each compareIs), requestOpsIsW.
func (m *mb) txn(t *pb.TxnRequest) {
	if t == nil {
		m.fail("nil txn")
		return
	}
	m.f("Txn{cmps=[")
	for _, c := range t.Compare {
		m.compare(c)
		m.f(",")
	}
	m.f("] then=[")
	for _, o := range t.Success {
		m.reqOp(o)
		m.f(",")
	}
	m.f("] else=[")
	for _, o := range t.Failure {
		m.reqOp(o)
		m.f(",")
	}
	m.f("]}")
}

// auth.ownPermW: not nil; PermType, Key, RangeEnd read; unknown fields ufWire permSchema (ub is
// existential: not part of the model).
func (m *mb) perm(p *authpb.Permission) {
	if p == nil {
		m.f("perm=none")
		return
	}
	if err := ufWire(permSchema, p.ProtoReflect().GetUnknown()); ufWireCheck && err != nil {
		m.fail("perm uf: " + err.Error())
		return
	}
	m.f("perm=(%d,%q,%q)", p.PermType, p.Key, p.RangeEnd)
}

// irrModel mirrors internalRaftRequestIs field by field (optReqIs: none iff nil; presentIs: a Bool).
func irrModel(r *pb.InternalRaftRequest) (string, bool) {
	m := &mb{ok: true}
	if r == nil {
		return "nil", false
	}
	m.f("ID=%d|", r.ID)
	if h := r.Header; h != nil {
		m.f("hdr=(%d,%q,%d)|", h.ID, h.Username, h.AuthRevision)
	} else {
		m.f("hdr=none|")
	}
	if r.Range != nil {
		m.rangeReq(r.Range)
	}
	m.f("|")
	if r.Put != nil {
		m.putReq(r.Put)
	}
	m.f("|")
	if r.DeleteRange != nil {
		m.delReq(r.DeleteRange)
	}
	m.f("|")
	if r.Txn != nil {
		m.txn(r.Txn)
	}
	m.f("|")
	if c := r.Compaction; c != nil {
		m.f("compact=%d", c.Revision) // Physical not in the model
	}
	m.f("|")
	if g := r.LeaseGrant; g != nil {
		m.f("lg=(%d,%d)", g.ID, g.TTL)
	}
	if g := r.LeaseRevoke; g != nil {
		m.f("lr=%d", g.ID)
	}
	if a := r.Alarm; a != nil {
		m.f("alarm=(%d,%d,%d)", a.Action, a.Alarm, a.MemberID)
	}
	if lc := r.LeaseCheckpoint; lc != nil {
		m.f("lc=[")
		for _, c := range lc.Checkpoints {
			if c == nil {
				m.fail("nil checkpoint")
				break
			}
			m.f("(%d,%d)", c.ID, c.Remaining_TTL)
		}
		m.f("]")
	}
	m.f("|en=%v dis=%v st=%v|", r.AuthEnable != nil, r.AuthDisable != nil, r.AuthStatus != nil)
	if a := r.Authenticate; a != nil {
		m.f("authn=(%q,%q,%q)", a.Name, a.Password, a.SimpleToken)
	}
	if u := r.AuthUserAdd; u != nil {
		nob := false
		if u.Options != nil {
			if err := ufWire(userOptsSchema, u.Options.ProtoReflect().GetUnknown()); err != nil {
				m.fail("opts uf: " + err.Error())
			}
			nob = u.Options.NoPassword
		}
		m.f("ua=(%q,%q,%q,%v)", u.Name, u.Password, u.HashedPassword, nob)
	}
	if u := r.AuthUserDelete; u != nil {
		m.f("ud=%q", u.Name)
	}
	if u := r.AuthUserGet; u != nil {
		m.f("ug=%q", u.Name)
	}
	if u := r.AuthUserChangePassword; u != nil {
		m.f("ucp=(%q,%q,%q)", u.Name, u.Password, u.HashedPassword)
	}
	if u := r.AuthUserGrantRole; u != nil {
		m.f("ugr=(%q,%q)", u.User, u.Role)
	}
	if u := r.AuthUserRevokeRole; u != nil {
		m.f("urr=(%q,%q)", u.Name, u.Role)
	}
	m.f("|ul=%v rl=%v|", r.AuthUserList != nil, r.AuthRoleList != nil)
	if u := r.AuthRoleAdd; u != nil {
		m.f("ra=%q", u.Name)
	}
	if u := r.AuthRoleDelete; u != nil {
		m.f("rd=%q", u.Role)
	}
	if u := r.AuthRoleGet; u != nil {
		m.f("rg=%q", u.Role)
	}
	if u := r.AuthRoleGrantPermission; u != nil {
		m.f("rgp=(%q,", u.Name)
		m.perm(u.Perm)
		m.f(")")
	}
	if u := r.AuthRoleRevokePermission; u != nil {
		m.f("rrp=(%q,%q,%q)", u.Role, u.Key, u.RangeEnd)
	}
	if c := r.ClusterVersionSet; c != nil {
		m.f("cvs=%q", c.Ver)
	}
	if c := r.ClusterMemberAttrSet; c != nil {
		if c.MemberAttributes == nil {
			m.fail("nil attrs")
		} else {
			m.f("cmas=(%d,%q,%q)", c.Member_ID, c.MemberAttributes.Name, c.MemberAttributes.ClientUrls)
		}
	}
	if d := r.DowngradeInfoSet; d != nil {
		m.f("dis=(%v,%q)", d.Enabled, d.Ver)
	}
	m.f("|dvt=%v", r.DowngradeVersionTest != nil)
	return m.sb.String(), m.ok
}

var _ = membershippb.ClusterVersionSetRequest{}

// ---- apply.irrPutsLe and the depth (IrrDepth.lean) ----

func putsLe(n int, r *pb.InternalRaftRequest) bool {
	if p := r.Put; p != nil && (len(p.Key) > n || len(p.Value) > n) {
		return false
	}
	var walk func(t *pb.TxnRequest) bool
	walk = func(t *pb.TxnRequest) bool {
		if t == nil {
			return true
		}
		for _, ops := range [][]*pb.RequestOp{t.Success, t.Failure} {
			for _, o := range ops {
				switch x := o.Request.(type) {
				case *pb.RequestOp_RequestPut:
					if len(x.RequestPut.Key) > n || len(x.RequestPut.Value) > n {
						return false
					}
				case *pb.RequestOp_RequestTxn:
					if !walk(x.RequestTxn) {
						return false
					}
				}
			}
		}
		return true
	}
	return walk(r.Txn)
}

// TxnOp.msgDepth / TxnModel.msgDepth, as IrrDepth.lean defines them.
func opDepth(o *pb.RequestOp) int {
	if t, ok := o.Request.(*pb.RequestOp_RequestTxn); ok {
		return 2 + innerMax(t.RequestTxn)
	}
	return 2
}

func innerMax(t *pb.TxnRequest) int {
	d := 0
	if len(t.Compare) > 0 {
		d = 1
	}
	for _, ops := range [][]*pb.RequestOp{t.Success, t.Failure} {
		for _, o := range ops {
			if x := opDepth(o); x > d {
				d = x
			}
		}
	}
	return d
}

func txnModelDepth(t *pb.TxnRequest) int { return 1 + innerMax(t) }

// apply.irrDepthOk
func irrDepthOk(r *pb.InternalRaftRequest) bool {
	if r.Txn == nil {
		return true
	}
	return txnModelDepth(r.Txn)+1 <= 10000
}
