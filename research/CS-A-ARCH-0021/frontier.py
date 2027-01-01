"""Paired restricted and relaxed interval diagrams. Bin Huang, assisted by OpenAI Codex."""


def dominates(x,y):
    return x[0]>=y[0] and all(a<=b for a,b in zip(x[1],y[1]))


def diagram(jobs,free,width,relaxed):
    if type(width)!=int or width<=0:
        raise ValueError("positive width required")
    # A profile is future occupation, relative to the current job start.
    # Only the constructive pass stores selected job indices.
    layer=[(0,(0,)*len(free),())]
    start=0
    for i in sorted(range(len(jobs)),key=lambda i:jobs[i][0]):
        a,b,s,c=jobs[i]
        steps=[]
        for v,u,path in layer:
            u=u[a-start:]
            steps.append((v,u,path))
            if all(u[t-a]+s<=free[t] for t in range(a,b)):
                w=tuple(q+s for q in u[:b-a])+u[b-a:]
                steps.append((v+c,w,() if relaxed else path+(i,)))
        start=a
        # A later equal-value profile can dominate an earlier one only
        # if it has smaller total load. Sorting excludes this case.
        steps.sort(key=lambda x:(-x[0],sum(x[1])))
        layer=[]
        for row in steps:
            if not any(dominates(t,row) for t in layer):
                layer.append(row)
        if len(layer)>width:
            if relaxed:
                tail=layer[width-1:]
                envelope=tuple(map(min,zip(*(x[1] for x in tail))))
                layer=layer[:width-1]+[(tail[0][0],envelope,())]
            else:
                layer=layer[:width]
    return layer[0][0],layer[0][2]


def frontier(jobs,free,width):
    value,take=diagram(jobs,free,width,False)
    bound,_=diagram(jobs,free,width,True)
    assert value<=bound
    return value,bound,[jobs[i] for i in take]
