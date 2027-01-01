// Record each right-side bit by counting the seam bonds strictly to its left.
// Group all requested pairs in one contraction. Slots 1,...,2*k-1 are physical.
#pragma once
static void sides(const Basis& B, const Vec& left, const Vec& right, const vector<int>& faces, double x) {
    const int r=int(faces.size());
    if (!r || r>6 || r%2) throw runtime_error("expected one to three pairs");
    for (int h:faces) if (h<1 || h>=B.m-1) throw runtime_error("probe outside the seam");
    using Joint=array<Block,16>;
    vector<Joint> P(1<<r);
    for (size_t i=0;i<left.size();++i) {
        auto w=B.word[i];
        if (symbol(w,0)) {
            for (auto v:left[i]) assert(v==0.);
            continue;
        }
        int side=0,mask=0;
        for (int j=1;j<B.m;++j) {
            side^=!!symbol(w,j);
            for (int h=0;h<r;++h)
                if (j==faces[h]) mask|=side<<h;
        }
        assert(side==1);
        auto& J=P[mask];
        for (int l=0;l<16;++l) if (left[i][l])
            for (int h=0;h<16;++h) J[h][l]+=left[i][l]*right[i][h];
    }
    for (int i=0;i<r;i+=2) {
        array<Joint,4> out{};
        for (int b=0;b<1<<r;b++) {
            auto& J=out[(b>>i)&3];
            for (int h=0;h<16;h++)
                for (int l=0;l<16;l++) J[h][l]+=P[b][h][l];
        }
        for (auto& J:out) for (auto& row:J) for(double a:row) cout<<' '<<a/x;
    }
    cout<<endl;
}
