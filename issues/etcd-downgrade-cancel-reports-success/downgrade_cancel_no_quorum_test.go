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

package integration

import (
	"context"
	"fmt"
	"testing"
	"time"

	"github.com/Masterminds/semver/v3"
	"github.com/stretchr/testify/require"

	"go.etcd.io/etcd/api/v3/version"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

// TestDowngradeCancelWithoutQuorum ensures that a downgrade cancellation that
// returned no error has cancelled the downgrade.
func TestDowngradeCancelWithoutQuorum(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 3})
	defer clus.Terminate(t)
	cli := clus.Client(0)

	v := semver.MustParse(version.Version)
	target := fmt.Sprintf("%d.%d", v.Major(), v.Minor()-1)
	_, err := cli.Downgrade(t.Context(), clientv3.DowngradeEnable, target)
	require.NoError(t, err)

	clus.Members[1].Stop(t)
	clus.Members[2].Stop(t)
	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()
	_, cancelErr := cli.Downgrade(ctx, clientv3.DowngradeCancel, "")

	require.NoError(t, clus.Members[1].Restart(t))
	require.NoError(t, clus.Members[2].Restart(t))
	clus.WaitLeader(t)
	_, err = cli.Get(t.Context(), "foo") // the member is up to date
	require.NoError(t, err)
	resp, err := cli.Status(t.Context(), clus.Members[0].GRPCURL)
	require.NoError(t, err)
	if cancelErr == nil {
		require.Falsef(t, resp.DowngradeInfo.Enabled, "cancel returned no error, but the downgrade to %s is still enabled", resp.DowngradeInfo.TargetVersion)
	}
}
