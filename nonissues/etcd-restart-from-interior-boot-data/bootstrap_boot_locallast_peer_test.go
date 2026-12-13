// Copyright 2026 The etcd Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

package etcdserver_test

import (
	"bytes"
	"context"
	"encoding/binary"
	"fmt"
	"io"
	"log"
	"net/http"
	"net/http/httptest"
	"strings"
	"sync"
	"testing"
	"time"

	"google.golang.org/protobuf/proto"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/version"
	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/etcdserver"
	"go.etcd.io/etcd/server/v3/etcdserver/api/etcdhttp"
	"go.etcd.io/etcd/server/v3/lease/leasepb"
	"go.etcd.io/raft/v3/raftpb"
)

// lockedBuf collects the peer http.Server's ErrorLog (where net/http reports a recovered handler
// panic; embed.servePeers discards it).
type lockedBuf struct {
	mu sync.Mutex
	b  bytes.Buffer
}

func (l *lockedBuf) Write(p []byte) (int, error) {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.b.Write(p)
}

func (l *lockedBuf) String() string {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.b.String()
}

// TestRestartLocalLastWindowPeer: the restarted member's peer handler (etcdhttp.NewPeerHandler, as
// embed.servePeers serves it right after Start) in the window, with every kind of request a remote
// peer sends.
func TestRestartLocalLastWindowPeer(t *testing.T) {
	errLog := &lockedBuf{}
	etcdserver.RunLocalLastRestart(t, func(t *testing.T, w etcdserver.LocalLastWindow) {
		s := w.Srv
		ids := w.IDs
		local := s.MemberID()
		cid := s.Cluster().ID()
		hs := httptest.NewUnstartedServer(etcdhttp.NewPeerHandler(s.Logger(), s))
		hs.Config.ErrorLog = log.New(errLog, "", 0)
		hs.Start()
		// Closed after RunLocalLastRestart's HardStop, which ends the attached stream.
		t.Cleanup(hs.Close)
		t.Logf("window: local %v, cluster %v, term %d, leader %v", local, cid, s.Term(), s.Leader())

		peerHdr := func(req *http.Request, from types.ID) {
			req.Header.Set("X-Server-From", from.String())
			req.Header.Set("X-Server-Version", version.Version)
			req.Header.Set("X-Min-Cluster-Version", version.MinClusterVersion)
			req.Header.Set("X-Etcd-Cluster-ID", cid.String())
			req.Header.Set("X-PeerURLs", "http://127.0.0.1:1") // nothing listens there
		}
		do := func(name, method, p string, body []byte, from types.ID, extra func(*http.Request), timeout time.Duration) {
			ctx, cancel := context.WithTimeout(context.Background(), timeout)
			defer cancel()
			req, err := http.NewRequestWithContext(ctx, method, hs.URL+p, bytes.NewReader(body))
			if err != nil {
				t.Fatal(err)
			}
			if from != 0 {
				peerHdr(req, from)
			}
			if extra != nil {
				extra(req)
			}
			start := time.Now()
			before := len(errLog.String())
			defer func() {
				time.Sleep(20 * time.Millisecond)
				if d := errLog.String()[before:]; strings.Contains(d, "panic") {
					first := strings.SplitN(d, "\n", 2)[0]
					t.Logf("window: PEER %s: PANIC recovered by net/http: %s", name, first)
					if !strings.HasPrefix(name, "raft MsgHeartbeat to wrong id") {
						t.Errorf("unexpected peer handler panic on %s: %s", name, d)
					}
				}
			}()
			resp, err := http.DefaultClient.Do(req)
			if err != nil {
				t.Logf("window: PEER %s (%s %s): err=%v after %v", name, method, p, err, time.Since(start).Round(time.Millisecond))
				return
			}
			defer resp.Body.Close()
			var rb []byte
			if strings.HasPrefix(p, "/raft/stream/") && resp.StatusCode == http.StatusOK {
				rb = []byte("<stream attached; body not read>")
			} else {
				rb, _ = io.ReadAll(resp.Body)
			}
			if len(rb) > 300 {
				rb = append(rb[:300], "..."...)
			}
			t.Logf("window: PEER %s (%s %s): %d %q (%v)", name, method, p, resp.StatusCode, rb, time.Since(start).Round(time.Millisecond))
		}
		raftMsg := func(typ raftpb.MessageType, from types.ID, term, index, logTerm uint64) []byte {
			b, err := proto.Marshal(&raftpb.Message{Type: typ.Enum(), To: proto.Uint64(uint64(local)),
				From: proto.Uint64(uint64(from)), Term: proto.Uint64(term), Index: proto.Uint64(index),
				LogTerm: proto.Uint64(logTerm), Commit: proto.Uint64(0)})
			if err != nil {
				t.Fatal(err)
			}
			return b
		}
		unknown := types.ID(0x1234)

		do("members", "GET", "/members", nil, 0, nil, 3*time.Second)
		do("version", "GET", "/version", nil, 0, nil, 3*time.Second)
		// A linearizable read (ReqTimeout, 5.2s here): no leader in the window.
		do("downgrade-enabled", "GET", "/downgrade/enabled", nil, 0, nil, 8*time.Second)
		do("hashkv", "GET", etcdserver.PeerHashKVPath, []byte(`{"revision":0}`), 0,
			func(r *http.Request) { r.Header.Set("X-Etcd-Cluster-ID", cid.String()) }, 3*time.Second)
		do("promote known (ids[0])", "POST", fmt.Sprintf("/members/promote/%d", uint64(ids[0])), nil, 0, nil, 3*time.Second)
		do("promote boot-not-applied (ids[1])", "POST", fmt.Sprintf("/members/promote/%d", uint64(ids[1])), nil, 0, nil, 3*time.Second)
		do("promote local", "POST", fmt.Sprintf("/members/promote/%d", uint64(local)), nil, 0, nil, 3*time.Second)
		do("promote unknown", "POST", fmt.Sprintf("/members/promote/%d", uint64(unknown)), nil, 0, nil, 3*time.Second)
		ka, _ := proto.Marshal(&pb.LeaseKeepAliveRequest{ID: 1})
		do("leases keepalive", "POST", "/leases", ka, 0, nil, 3*time.Second)
		ttl, _ := proto.Marshal(&leasepb.LeaseInternalRequest{LeaseTimeToLiveRequest: &pb.LeaseTimeToLiveRequest{ID: 1}})
		do("leases internal ttl", "POST", "/leases/internal", ttl, 0, nil, 3*time.Second)
		do("raft probing", "GET", "/raft/probing", nil, 0, nil, 3*time.Second)

		// Streams: from a member of the applied prefix, from a boot member not yet applied, from an
		// unknown id.
		for _, c := range []struct {
			name string
			from types.ID
		}{{"stream message from ids[0] (member)", ids[0]}, {"stream message from ids[1] (boot, not applied)", ids[1]},
			{"stream msgappv2 from ids[0]", ids[0]}, {"stream message from unknown", unknown}} {
			kind := "message"
			if strings.Contains(c.name, "msgappv2") {
				kind = "msgapp"
			}
			from := c.from
			do(c.name, "GET", "/raft/stream/"+kind+"/"+from.String(), nil, from,
				func(r *http.Request) { r.Header.Set("X-Raft-To", local.String()) }, 2*time.Second)
		}

		term := s.Term()
		// Pipeline messages (rafthttp's POST /raft), as a leader of the prefix and as a candidate not
		// yet in the applied members.
		do("raft MsgHeartbeat from ids[0] (member)", "POST", "/raft",
			raftMsg(raftpb.MessageType_MsgHeartbeat, ids[0], term+1, 0, 0), ids[0], nil, 3*time.Second)
		t.Logf("window: after heartbeat: term %d leader %v", s.Term(), s.Leader())
		do("raft MsgHeartbeat from ids[1] (boot, not applied)", "POST", "/raft",
			raftMsg(raftpb.MessageType_MsgHeartbeat, ids[1], term+1, 0, 0), ids[1], nil, 3*time.Second)
		do("raft MsgPreVote from ids[1] (boot, not applied)", "POST", "/raft",
			raftMsg(raftpb.MessageType_MsgPreVote, ids[1], term+3, 100, term+2), ids[1], nil, 3*time.Second)
		do("raft MsgVote from ids[1] (boot, not applied)", "POST", "/raft",
			raftMsg(raftpb.MessageType_MsgVote, ids[1], term+2, 100, term+1), ids[1], nil, 3*time.Second)
		t.Logf("window: after vote: term %d leader %v", s.Term(), s.Leader())
		do("raft MsgHeartbeat from unknown", "POST", "/raft",
			raftMsg(raftpb.MessageType_MsgHeartbeat, unknown, term+2, 0, 0), unknown, nil, 3*time.Second)
		do("raft MsgHeartbeat to wrong id", "POST", "/raft",
			func() []byte {
				b, _ := proto.Marshal(&raftpb.Message{Type: raftpb.MessageType_MsgHeartbeat.Enum(), To: proto.Uint64(uint64(ids[0])),
					From: proto.Uint64(uint64(ids[1])), Term: proto.Uint64(term + 2)})
				return b
			}(), ids[1], nil, 3*time.Second)
		// The snapshot endpoint with a non-snapshot message (length-prefixed, as messageEncoder writes).
		hb := raftMsg(raftpb.MessageType_MsgHeartbeat, ids[0], term+2, 0, 0)
		var sb bytes.Buffer
		binary.Write(&sb, binary.BigEndian, uint64(len(hb)))
		sb.Write(hb)
		do("raft snapshot (non-snap message)", "POST", "/raft/snapshot", sb.Bytes(), ids[0], nil, 3*time.Second)
		do("members again", "GET", "/members", nil, 0, nil, 3*time.Second)

	})
	// Every panic is attributed to its request above. The one expected: a raft message the server
	// rejects (here: addressed to another member) makes the pipeline handler answer 500 and panic,
	// at any time, not only in this window (issues/etcd-rafthttp-pipeline-process-error-panic.md).
	t.Logf("peer http.Server ErrorLog (whole run):\n%s", errLog.String())
}
