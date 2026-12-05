// Package jsonpkgtest: types for jsongen's same-package mode (models/json/jsongen_core.py, THE
// SAME-PACKAGE METHODS; mit-pdos/etcd-grove#24, J3). json.toml's roots get the generated methods
// (json_model_gen.go, a model build's); dispatch_test.go checks, in the real build and in the
// encoding/json model's (run.sh in internal/jsonstreamtest... see dispatch_test.go), that
// Marshal, Unmarshal and Encoder.Encode give the same results.
package jsonpkgtest

import "encoding/json"

// Attrs is embedded in Rec (its fields promoted), as membership's RaftAttributes in Member.
type Attrs struct {
	URLs    []string `json:"urls,omitempty"`
	Learner bool     `json:"isLearner,omitempty"`
}

// Rec is a root: an embedded struct, a pointer field and an unexported field (ignored).
type Rec struct {
	ID uint64 `json:"id"`
	Attrs
	Name  string  `json:"name"`
	Next  *Attrs  `json:"next,omitempty"`
	hidden int
}

// Ctx embeds Rec and is a root itself (its own methods shadow Rec's), as ConfigChangeContext.
type Ctx struct {
	Rec
	Promote bool `json:"isPromote"`
}

// Wrap embeds Rec and is not a root: it has Rec's methods by promotion, so the model's dispatch
// reaches Rec's methods with a Wrap, which are not modelled there (stuck); real encoding/json
// encodes it by its own structure.
type Wrap struct {
	Rec
	Extra int `json:"extra"`
}

// Batch is a root whose Recs sit in a slice and behind a pointer: encoded at their addresses, only
// their encoded fields read (jsongen_core.py, READS; reads_test.go).
type Batch struct {
	Recs []Rec `json:"recs"`
	Ptr  *Rec  `json:"ptr,omitempty"`
}

// token is an unexported root (as k8s's storage.continueToken).
type token struct {
	Version string `json:"v"`
	Rev     int64  `json:"rv"`
}

// NewToken returns a token (for the tests).
func NewToken(v string, r int64) any { return token{Version: v, Rev: r} }

// TokenPtr returns a *token (for the tests).
func TokenPtr() any { return &token{} }

// Member, RaftAttrs and MemberAttrs are etcd's membership.Member, RaftAttributes and Attributes
// (server/v3/etcdserver/api/membership/member.go at the etcd pin; MemberID is types.ID, a uint64
// with no JSON methods): the element dispatch's etcd shapes, **Member (snapshotmeta.ReadMembers)
// and *[]*Member (getClusterFromRemotePeers), in dispatch_elems_test.go.
type MemberID uint64

type RaftAttrs struct {
	PeerURLs  []string `json:"peerURLs"`
	IsLearner bool     `json:"isLearner,omitempty"`
}

type MemberAttrs struct {
	Name       string   `json:"name,omitempty"`
	ClientURLs []string `json:"clientURLs,omitempty"`
}

type Member struct {
	ID MemberID `json:"id"`
	RaftAttrs
	MemberAttrs
}

// Raw holds a RawMessage, whose bytes nest as deep as they are written: the marshal dispatch's
// nesting bound (notes/axiom-review/json-marshal-elems.md, CX1).
type Raw struct {
	R json.RawMessage `json:"r"`
}
