// Exact feasibility of positive lengths via the signed-literal double cover.
// cols: distinct unordered pairs of literals, sign bit 1 means +.
// Removing duplicate columns preserves strict feasibility by equal splitting.
static bool flowMetric(int r, const vector<pair<int,int>>& cols) {
  const int n=2*r, source=n, sink=n+1, N=n+2;
  const int scale=2*int(cols.size())+1;
  vector<int> demand(n);
  for(int i=0;i<r;i++) {
    int q=i<3?7:(i<7?4:0);
    demand[2*i]=-scale*q; demand[2*i+1]=scale*q;
  }
  vector<pair<int,int>> arcs;
  for(auto [a,b]:cols) {
    arcs.push_back({a,b^1}); arcs.push_back({b,a^1});
  }
  // Subtract the lower bound 1 on every arc.
  for(auto [u,v]:arcs) { demand[u]--; demand[v]++; }
  int total=0;
  for(int b:demand) if(b>0) total+=b;
  vector<vector<int>> cap(N,vector<int>(N,0));
  for(auto [u,v]:arcs) if(u!=v) cap[u][v]+=total;
  for(int u=0;u<n;u++) {
    if(demand[u]>0) cap[source][u]=demand[u];
    if(demand[u]<0) cap[u][sink]=-demand[u];
  }
  int sent=0;
  while(sent<total) {
    vector<int> pred(N,-1); pred[source]=source;
    queue<int> q; q.push(source);
    while(!q.empty() && pred[sink]<0) {
      int u=q.front();q.pop();
      for(int v=0;v<N;v++) if(pred[v]<0 && cap[u][v]>0) {
        pred[v]=u;q.push(v);
      }
    }
    if(pred[sink]<0) return false;
    int add=total-sent;
    for(int v=sink;v!=source;v=pred[v]) add=min(add,cap[pred[v]][v]);
    for(int v=sink;v!=source;v=pred[v]) {
      cap[pred[v]][v]-=add;cap[v][pred[v]]+=add;
    }
    sent+=add;
  }
  return true;
}
