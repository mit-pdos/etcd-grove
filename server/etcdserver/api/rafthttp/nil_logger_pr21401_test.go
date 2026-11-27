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

package rafthttp

import (
	"testing"

	"go.etcd.io/raft/v3/raftpb"
)

// TestLogRaftCommunicationNilLogger (etcd-io/etcd#21401): rafthttp accepts a
// Transport whose Logger is nil (every other use of a logger in the package
// checks `lg != nil`, and the package's own tests build `&Transport{...}`
// without one), but the PR's logRaftCommunication calls lg.Core()
// unconditionally, so every message a pipeline or stream sends or receives
// with a nil logger dereferences nil. Before the PR, TestPipelineSend and
// TestSendMessage passed; with it, they crash the test binary.
func TestLogRaftCommunicationNilLogger(t *testing.T) {
	defer func() {
		if r := recover(); r != nil {
			t.Fatalf("logRaftCommunication with a nil logger panicked: %v", r)
		}
	}()
	logRaftCommunication(nil, 1, &raftpb.Message{Type: raftpb.MsgApp.Enum()}, 2, "send")
}
